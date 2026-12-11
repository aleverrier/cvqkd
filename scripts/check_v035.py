#!/usr/bin/env python3
"""Rebuild the selected project's source closure; preserve resumable evidence.

Dependency objects are imported from the unchanged pinned packages. No inherited
CVQKD object is on LEAN_PATH. --resume reuses only objects built by this script
whose source AND dependency-object hashes still match. Audit/Lean kernel replay
are separate recorded commands, not claims implied by this source build.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from toolchain_utils import resolve_toolchain


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def stable(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def artifacts(paths):
    return {str(p.resolve()): sha(p) for root in paths for p in sorted(Path(root).rglob('*.olean*'))
            if p.is_file()}


def main():
    if sys.flags.optimize:
        raise RuntimeError('Run without Python optimization: validation assertions must remain enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', action='append', default=[])
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--max-seconds', type=int, default=3600)
    parser.add_argument('--module-timeout', type=int, default=300)
    args = parser.parse_args()
    assert args.max_seconds > 0 and args.module_timeout > 0
    def interrupted(signum, _frame):
        raise KeyboardInterrupt(f'Interrupted by signal {signum}')
    signal.signal(signal.SIGTERM, interrupted)
    targets = args.target or ['CVQKD.V035']
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=args.resume)
    obj = out / 'objects'
    obj.mkdir(exist_ok=True)
    toolchain = resolve_toolchain(ROOT)
    tool = (toolchain / 'bin' / 'lake').resolve()
    env = os.environ.copy()
    env['PATH'] = str(tool.parent) + os.pathsep + env.get('PATH', '')
    env['LEAN_NUM_THREADS'] = '1'
    env.pop('LEAN_PATH', None)
    lake_path = subprocess.check_output([str(tool), 'env', 'printenv', 'LEAN_PATH'],
                                       cwd=ROOT, env=env, text=True).strip()
    dependencies = []
    for entry in lake_path.split(os.pathsep):
        if not entry:
            continue
        p = (ROOT / entry).resolve()
        if p == (ROOT / '.lake/build/lib/lean').resolve():
            continue
        dependencies.append(str(p))
    env['LEAN_PATH'] = os.pathsep.join([str(obj)] + dependencies)
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    pin_receipt = {}
    for package in manifest['packages']:
        name = package['name'].replace('«', '').replace('»', '')
        path = ROOT / manifest['packagesDir'] / name
        actual = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
        dirty = subprocess.check_output(['git', '-C', str(path), 'status', '--porcelain',
                                         '--untracked-files=no'], text=True).strip()
        assert actual == package['rev'] and not dirty, f'Dependency drift: {name}'
        pin_receipt[name] = {'revision': actual, 'path': str(path.resolve()), 'tracked_clean': True}
    allowed = {(Path(p['path']) / '.lake/build/lib/lean').resolve() for p in pin_receipt.values()}
    allowed.add((toolchain / 'lib/lean').resolve())
    # macOS may report Physlib/physlib with different spelling for one inode.
    dependencies = [str(next((a for a in allowed if Path(p) == a or
                    (Path(p).exists() and a.exists() and Path(p).samefile(a))), Path(p)))
                    for p in dependencies]
    # Deduplicate toolchain/package roots that may appear twice in Lake's LEAN_PATH.
    dependencies = list(dict.fromkeys(dependencies))
    assert all(Path(p) in allowed for p in dependencies), f'Unexpected dependency search path: {dependencies}'
    assert all(not (Path(p)/'CVQKD').exists() and not (Path(p)/'CVQKD.olean').exists()
               for p in dependencies), 'Inherited CVQKD dependency objects'
    env['LEAN_PATH'] = os.pathsep.join([str(obj)] + dependencies)
    print('Freezing pinned dependency object bytes before source checking.', flush=True)
    dependency_artifacts = artifacts(dependencies)
    assert dependency_artifacts, 'No dependency artifacts found'
    driver_sha = sha(__file__)
    modules = {'.'.join(p.relative_to(ROOT / 'formal').with_suffix('').parts): p
               for p in (ROOT / 'formal').rglob('*.lean')}
    order, graph, visiting, visited = [], {}, set(), set()

    def visit(module):
        if module in visited:
            return
        assert module not in visiting, f'Import cycle: {module}'
        visiting.add(module)
        graph[module] = re.findall(r'^import\s+(CVQKD[\w.]*)', modules[module].read_text(), re.M)
        for dependency in graph[module]:
            visit(dependency)
        visiting.remove(module)
        visited.add(module)
        order.append(module)

    for module in targets:
        visit(module)
    summary_path = out / 'source-build.json'
    if args.resume:
        summary = json.loads(summary_path.read_text())
        assert summary['lean_sha256'] == sha(tool.parent / 'lean')
        assert summary['pins'] == {p: sha(ROOT / p) for p in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')}
        assert summary['source_driver_sha256'] == driver_sha, 'Source driver changed on resume'
        assert summary['dependencies'] == pin_receipt, 'Dependency source identity changed on resume'
        assert summary['dependency_artifacts'] == dependency_artifacts, 'Dependency objects changed on resume'
        assert summary['dependency_artifacts_sha256'] == stable(dependency_artifacts)
    else:
        summary = {'started_utc': datetime.now(timezone.utc).isoformat(),
                   'base_revision': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                   'lean_sha256': sha(tool.parent / 'lean'), 'threads': 1,
                   'source_driver_sha256': driver_sha,
                   'dependency_artifacts': dependency_artifacts,
                   'dependency_artifacts_sha256': stable(dependency_artifacts),
                   'pins': {p: sha(ROOT / p) for p in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')},
                   'dependencies': pin_receipt, 'steps': [], 'completed': {}}
    summary.update(status='running', targets=targets, modules=order, lean_path=env['LEAN_PATH'].split(os.pathsep),
                   dependency_source_rebuild=False, inherited_project_objects_used=False)
    start = time.monotonic()
    summary.setdefault('invocations', []).append(dict(command=[sys.executable, *sys.argv],
        started_utc=datetime.now(timezone.utc).isoformat(), source_driver_sha256=driver_sha))

    def save():
        temporary = summary_path.with_suffix('.json.tmp')
        temporary.write_text(json.dumps(summary, indent=2) + '\n')
        temporary.replace(summary_path)

    save()
    try:
        for index, module in enumerate(order, 1):
            source = modules[module]
            target = obj / Path(*module.split('.')).with_suffix('.olean')
            signature = {'source_sha256': sha(source), 'dependency_objects': {
                d: sha(obj / Path(*d.split('.')).with_suffix('.olean')) for d in graph[module]}}
            previous = summary['completed'].get(module)
            if previous and target.exists() and previous['inputs'] == signature and previous['object_sha256'] == sha(target):
                continue
            if time.monotonic() - start > args.max_seconds:
                raise TimeoutError('Campaign time bound reached; completed objects and logs preserved')
            target.parent.mkdir(parents=True, exist_ok=True)
            label = f'{len(summary["steps"]):04d}-{module}'
            log = out / (label + '.log')
            command = [str(tool.parent / 'lean'), '-j1', '--root=' + str(ROOT / 'formal'),
                       '-DautoImplicit=false', '-DwarningAsError=true', '-o', str(target), str(source)]
            print(f'[{index}/{len(order)}] Source check {module}', flush=True)
            began = time.monotonic()
            timed_out = False
            result = {'module': module, 'command': command, 'exit_status': None,
                      'status': 'running', 'log': log.name, 'timed_out': False}
            summary['steps'].append(result)
            save()
            with log.open('w') as handle:
                handle.write('Command: ' + json.dumps(command) + '\n')
                handle.flush()
                child = subprocess.Popen(command, cwd=ROOT, env=env, stdout=handle,
                                         stderr=subprocess.STDOUT, start_new_session=True)
                try:
                    while child.poll() is None:
                        try:
                            child.wait(timeout=20)
                        except subprocess.TimeoutExpired:
                            print(f'  {module}: {time.monotonic()-began:.0f}s; partial log saved', flush=True)
                        if time.monotonic() - began > args.module_timeout or time.monotonic() - start > args.max_seconds:
                            timed_out = True
                            break
                finally:
                    if child.poll() is None:
                        os.killpg(child.pid, signal.SIGTERM)
                        try:
                            child.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            os.killpg(child.pid, signal.SIGKILL)
                            child.wait()
                    handle.flush()
                    result.update(exit_status=child.returncode, elapsed_seconds=time.monotonic()-began,
                                  log_sha256=sha(log), timed_out=timed_out,
                                  status='passed' if child.returncode == 0 and not timed_out else 'failed_or_interrupted')
                    save()
            if child.returncode or timed_out:
                save()
                raise RuntimeError(log.read_text()[-12000:])
            assert sha(source) == signature['source_sha256'], f'Source changed during checking: {module}'
            summary['completed'][module] = {'inputs': signature, 'object_sha256': sha(target), 'step': len(summary['steps'])-1}
            save()
        for module in order:
            assert sha(modules[module]) == summary['completed'][module]['inputs']['source_sha256']
        assert artifacts(dependencies) == dependency_artifacts, 'Dependency objects changed during source build'
        for name, item in pin_receipt.items():
            assert subprocess.check_output(['git', '-C', item['path'], 'rev-parse', 'HEAD'], text=True).strip() == item['revision']
            assert not subprocess.check_output(['git', '-C', item['path'], 'status', '--porcelain', '--untracked-files=no'], text=True).strip()
        assert sha(__file__) == driver_sha, 'Source driver changed during source build'
        assert summary['pins'] == {p: sha(ROOT / p) for p in summary['pins']}, 'Pins changed during source build'
        summary['status'] = 'passed'
        print(f'Passed {len(order)} source modules; dependency objects imported at unchanged pins.', flush=True)
    except BaseException as error:
        summary['status'] = 'failed_or_interrupted'
        summary['failure'] = str(error)
        raise
    finally:
        summary['last_elapsed_seconds'] = time.monotonic() - start
        save()


if __name__ == '__main__':
    main()
