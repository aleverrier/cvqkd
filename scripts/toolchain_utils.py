"""Resolve the pinned Lean toolchain from local .toolchains/ or standard elan/PATH."""
from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess


def expected_lean_version(root: Path) -> str:
    text = (root / "lean-toolchain").read_text().strip()
    match = re.search(r"v?(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)$", text)
    if not match:
        raise RuntimeError(f"Unrecognised lean-toolchain specification: {text!r}")
    return match.group(1)


def resolve_toolchain(root: Path) -> Path:
    """Return the toolchain sysroot directory containing bin/{lean,lake,leanchecker}."""
    version = expected_lean_version(root)
    local_dir = root / ".toolchains"
    if local_dir.is_dir():
        for candidate in sorted(local_dir.glob(f"lean-{version}-*")):
            if (candidate / "bin" / "lean").is_file() and (candidate / "bin" / "lake").is_file():
                prefix = candidate.resolve()
                _verify_version(prefix / "bin" / "lean", version)
                return prefix

    env = os.environ.copy()
    lean_cmd = shutil.which("lean")
    elan_cmd = shutil.which("elan")
    prefix_text = None
    if lean_cmd:
        prefix_text = subprocess.check_output(
            [lean_cmd, "--print-prefix"], cwd=root, env=env, text=True
        ).strip()
    elif elan_cmd:
        real_lean = subprocess.check_output(
            [elan_cmd, "which", "lean"], cwd=root, env=env, text=True
        ).strip()
        prefix_text = subprocess.check_output(
            [real_lean, "--print-prefix"], cwd=root, env=env, text=True
        ).strip()
    else:
        raise RuntimeError(
            f"Could not locate Lean {version}. Install elan (https://github.com/leanprover/elan) "
            f"or place the pinned toolchain under {local_dir}/lean-{version}-*/."
        )

    prefix = Path(prefix_text).resolve()
    for binary in ("lean", "lake", "leanchecker"):
        if not (prefix / "bin" / binary).is_file():
            raise RuntimeError(f"Resolved Lean prefix {prefix} is missing bin/{binary}")
    _verify_version(prefix / "bin" / "lean", version)
    return prefix


def _verify_version(lean_bin: Path, version: str) -> None:
    actual = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
    if version not in actual:
        raise RuntimeError(
            f"Pinned Lean version mismatch: lean-toolchain requires {version}, "
            f"but {lean_bin} reports {actual!r}"
        )
