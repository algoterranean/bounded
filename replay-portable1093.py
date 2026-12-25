#!/usr/bin/env python3
"""Portable source-only replay of the frozen Cycle 1093 ATG package.

Expected layout: PNP/ and research/atg/formalization/ at repository root
(the original archive layout src/PNP/ is also accepted). Python 3.9+,
Git, and Lean v4.26.0 (installed e.g. by Elan) are required. No project
.olean from the cloud is read or trusted. Official Mathlib caches are
optional; --no-mathlib-cache builds the required Mathlib modules from source.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from dataclasses import dataclass
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

LEAN_VER = "4.26.0"
LEAN_COMMIT = "d8204c9fd894f91bbb2cdfec5912ec8196fd8562"
MATHLIB_COMMIT = "2df2f0150c275ad53cb3c90f7c98ec15a56a1a67"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4.git"
AUDIT = "SIXTYSEVENTH_PASS_AUDIT.txt"
PNP_MANIFEST = "pnp_frozen_extra1065/FULL_SOURCE_SHA256SUMS"
AUDIT_SHA = "c027d8e37add0a8f9b98d4551d5940bff3bf947123f249df482eeb7dd700ea9c"
PNP_MANIFEST_SHA = "3d703d3ab5993f3bdd306fe1f249046eecab52e6cc706bfda728b9596efcdaa6"
MATHLIB_MANIFEST_SHA = "b787693b47c8d434fcf5999f06b811e444a9fe83c88149476d6a5f64b770e9c1"
PDERIV_MANIFEST = "MATHLIB_PDERIV_1087_SOURCE_SHA256.txt"
PDERIV_MANIFEST_SHA = "9b581613d4042008d22d59054e5c404ba878b41da02a008abeae13cae87a3139"
HALL_SHA = "be1f6fb059f05a4bd9a957fa0e9735e8b5fa6aed40ca3ffb5c9db8e7763b05f4"
ATG_COUNT, PNP_COUNT, NAMED_COUNT, MATHLIB_COUNT = 2226, 516, 16378, 108
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def require(condition: bool, text: str) -> None:
    if not condition:
        raise RuntimeError(text)

def exact(path: Path, digest: str) -> None:
    require(path.is_file(), f"Missing audited file: {path}")
    require(sha(path) == digest, f"Source digest mismatch: {path}")

def run(cmd, cwd=None, env=None, capture=False, check=True):
    cmd = list(map(str, cmd))
    print("+", " ".join(cmd[:12]), ("..." if len(cmd) > 12 else ""), flush=True)
    return subprocess.run(cmd, cwd=cwd, env=env, check=check, text=True,
                          stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.STDOUT if capture else None)

def module_path(name: str, suffix: str = ".lean") -> Path:
    return Path(*name.split(".")).with_suffix(suffix)

def imports(path: Path) -> set[str]:
    # The frozen sources use one import command per physical line.
    # Strip nested block comments first so examples in prose are not edges.
    text = path.read_text(encoding="utf-8")
    # Lean comments can be nested. Preserve newlines but not commented imports.
    chars = []
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            chars.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            chars.append("  ")
            i += 2
        else:
            chars.append(text[i] if not depth or text[i] == "\n" else " ")
            i += 1
    out = set()
    for line in "".join(chars).splitlines():
        line = line.split("--", 1)[0]
        m = re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+(?:\s+[\w.]+)*)\s*$", line)
        if m:
            out.update(m[1].split())
    return out

def parse_sha_manifest(path: Path) -> dict[str, str]:
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})\s+(\S+)", line)
        require(bool(m), f"Invalid hash manifest entry: {line}")
        require(m[2] not in out, f"Duplicate manifest entry: {m[2]}")
        out[m[2]] = m[1]
    return out

def locate_root(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    for p in (Path.cwd().resolve(), *Path(__file__).resolve().parents):
        if (p / "research/atg/formalization" / AUDIT).is_file():
            return p
    raise RuntimeError("Run inside the replication repository or specify --root.")

@dataclass
class Mod:
    name: str
    source: Path
    root: Path
    digest: str
    deps: set[str]
    external: set[str]
    pnp: bool

def inventory(root: Path) -> tuple[dict[str, Mod], set[str]]:
    atg = root / "research/atg/formalization"
    audit_path = atg / AUDIT
    manifest_path = atg / PNP_MANIFEST
    exact(audit_path, AUDIT_SHA)
    exact(manifest_path, PNP_MANIFEST_SHA)
    exact(atg / PDERIV_MANIFEST, PDERIV_MANIFEST_SHA)
    audit_entries = re.findall(r"^([0-9a-f]{64})\s+(\d+)\s+(\S+\.lean)$",
                               audit_path.read_text(), re.M)
    require(len(audit_entries) == ATG_COUNT, "Wrong audited ATG module count")
    require(sum(int(e[1]) for e in audit_entries) == NAMED_COUNT, "Wrong audit theorem count")
    require(len({e[2] for e in audit_entries}) == ATG_COUNT, "Duplicate ATG audit entry")
    pnp_entries = parse_sha_manifest(manifest_path)
    require(len(pnp_entries) == PNP_COUNT, "Wrong frozen PNP source count")
    pnp_root = root if (root / "PNP").is_dir() else root / "src"
    modules: dict[str, Mod] = {}
    for h, count, rel in audit_entries:
        p = atg / rel
        exact(p, h)
        name = ".".join(Path(rel).with_suffix("").parts)
        require(name not in modules, f"Duplicate module {name}")
        modules[name] = Mod(name, p, atg, h, set(), imports(p), False)
    for rel, h in pnp_entries.items():
        p = pnp_root / rel
        exact(p, h)
        name = ".".join(Path(rel).with_suffix("").parts)
        require(name not in modules, f"Duplicate module {name}")
        modules[name] = Mod(name, p, pnp_root, h, set(), imports(p), True)

    external = set()
    for m in modules.values():
        m.deps = m.external & modules.keys()
        m.external -= m.deps
        external |= m.external
        for e in m.external:
            require(e.startswith(("Mathlib.", "Std.", "Lean.", "Init.")) or e in
                    {"Mathlib", "Std", "Lean", "Init"}, f"Unresolved module {e} imported by {m.name}")
        if m.pnp:
            require(all(e in {"Std", "Lean", "Init"} or e.startswith(("Std.", "Lean.", "Init."))
                        for e in m.external), f"Unexpected PNP external import in {m.name}")
            require(all(modules[d].pnp for d in m.deps), f"PNP cannot depend on ATG: {m.name}")
    mathmods = {e for e in external if e == "Mathlib" or e.startswith("Mathlib.")}
    require(len(mathmods) == MATHLIB_COUNT, f"Wrong Mathlib import count: {len(mathmods)}")
    # Independently discover PNP closure from all ATG modules.
    pnp_closure = {d for m in modules.values() if not m.pnp for d in m.deps if modules[d].pnp}
    todo = list(pnp_closure)
    while todo:
        for d in modules[todo.pop()].deps:
            if d not in pnp_closure:
                pnp_closure.add(d)
                todo.append(d)
    require(pnp_closure == {m.name for m in modules.values() if m.pnp},
            "Original PNP import closure differs from immutable frozen manifest")
    pending, done = set(modules), set()
    while pending:
        ready = {n for n in pending if modules[n].deps <= done}
        require(bool(ready), f"Cyclic local import graph near {sorted(pending)[:10]}")
        done |= ready
        pending -= ready
    print(f"Verified {ATG_COUNT} audited ATG + {PNP_COUNT} exact PNP modules; "
          f"{NAMED_COUNT} recorded named declarations; {len(mathmods)} direct Mathlib imports.")
    print("PNP source root:", pnp_root, flush=True)
    return modules, external

def select_closure(modules: dict[str, Mod], selected: list[str]) -> set[str]:
    if not selected:
        return set(modules)
    todo = [n.removesuffix(".lean").replace("/", ".") for n in selected]
    out = set()
    while todo:
        n = todo.pop()
        require(n in modules, f"Unknown audited module {n}")
        if n not in out:
            out.add(n)
            todo.extend(modules[n].deps)
    return out

def check_lean(root: Path, env: dict) -> str:
    p = run(["lean", "--version"], cwd=root, env=env, capture=True)
    version = p.stdout.strip()
    require(f"version {LEAN_VER}" in version and LEAN_COMMIT in version,
            f"Expected official Lean {LEAN_VER} ({LEAN_COMMIT}); got {version}")
    print(version)
    return version

def check_mathlib_checkout(mathlib: Path, root: Path, env: dict) -> None:
    rev = run(["git", "-C", mathlib, "rev-parse", "HEAD"], env=env, capture=True).stdout.strip()
    require(rev == MATHLIB_COMMIT, f"Wrong Mathlib commit: {rev}")
    dirty = run(["git", "-C", mathlib, "diff", "--quiet", "HEAD", "--"], env=env, check=False)
    require(dirty.returncode == 0, "Pinned Mathlib checkout has tracked modifications")
    require((mathlib / "lean-toolchain").read_text().strip() == f"leanprover/lean4:v{LEAN_VER}",
            "Mathlib toolchain changed")
    exact(mathlib / "lake-manifest.json", MATHLIB_MANIFEST_SHA)
    atg = root / "research/atg/formalization"
    for rel, h in parse_sha_manifest(atg / PDERIV_MANIFEST).items():
        exact(mathlib / rel, h)
    exact(mathlib / "Mathlib/Combinatorics/Hall/Finite.lean", HALL_SHA)

def check_mathlib_packages(mathlib: Path, env: dict) -> None:
    # Exact git revisions from the immutable upstream Lake manifest.
    manifest = json.loads((mathlib / "lake-manifest.json").read_text())
    for p in manifest["packages"]:
        if p.get("type") != "git":
            continue
        repo = mathlib / manifest["packagesDir"] / p["name"]
        rev = run(["git", "-C", repo, "rev-parse", "HEAD"], env=env, capture=True).stdout.strip()
        require(rev == p["rev"], f"Wrong dependency revision: {p['name']}: {rev}")
        dirty = run(["git", "-C", repo, "diff", "--quiet", "HEAD", "--"], env=env, check=False)
        require(dirty.returncode == 0, f"Tracked modifications in dependency: {p['name']}")

def setup_mathlib(mathlib: Path, root: Path, env: dict,
                  mods: set[str], no_cache: bool, run_dir: Path) -> str:
    if not mathlib.exists():
        mathlib.parent.mkdir(parents=True, exist_ok=True)
        run(["git", "clone", "--depth", "1", "--branch", "v4.26.0", MATHLIB_URL, mathlib], env=env)
    check_mathlib_checkout(mathlib, root, env)
    # Lake uses exact dependent revisions from the pinned manifest.
    targets = sorted(mods)
    if targets and not no_cache and any(not (mathlib / ".lake/build/lib/lean" / module_path(n, ".olean")).is_file() for n in targets):
        src_paths = [str(module_path(n)) for n in targets]
        cp = run(["lake", "exe", "cache", "get", *src_paths], cwd=mathlib, env=env, check=False)
        if cp.returncode:
            print("Official Mathlib prebuilt cache unavailable/incomplete; falling back to Lake source build.")
    if targets:
        # Cache retrieval may have missed Hall or PDeriv and their dependency objects.
        # Let Lake compile missing source from the official pinned checkout.
        missing = targets if no_cache else [n for n in targets if
                    not (mathlib / ".lake/build/lib/lean" / module_path(n, ".olean")).is_file()]
        if missing:
            run(["lake", "build", *missing], cwd=mathlib, env=env)
        # Import smoke catches a missing transitive object even if direct .olean exists.
        smoke = run_dir / "MathlibImports.lean"
        smoke.write_text("".join(f"import {n}\n" for n in targets), encoding="utf-8")
        cp = run(["lake", "env", "lean", str(smoke)], cwd=mathlib, env=env, check=False)
        if cp.returncode:
            run(["lake", "build", *targets], cwd=mathlib, env=env)
            run(["lake", "env", "lean", str(smoke)], cwd=mathlib, env=env)
    check_mathlib_checkout(mathlib, root, env)
    check_mathlib_packages(mathlib, env)
    # Lake path explicitly records exact package/build directories, not cloud paths.
    result = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, env=env, capture=True)
    return result.stdout.strip().splitlines()[-1]

def compile_modules(modules: dict[str, Mod], needed: set[str], root: Path,
                    run_dir: Path, mathlib: Path, lean_path: str,
                    env: dict, jobs: int) -> None:
    olean_dir = run_dir / "olean"
    log_dir = run_dir / "logs"
    olean_dir.mkdir(parents=True)
    log_dir.mkdir(parents=True)
    env = dict(env, LEAN_PATH=os.pathsep.join(x for x in [str(olean_dir), lean_path] if x))
    def build(n: str):
        m = modules[n]
        exact(m.source, m.digest)
        out = olean_dir / module_path(n, ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        log = log_dir / module_path(n, ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "--tstack=65536", f"--root={m.root}", "-o", str(out), str(m.source)]
        with log.open("w") as f:
            proc = subprocess.run(cmd, cwd=root if m.pnp else mathlib, env=env,
                                  stdout=f, stderr=subprocess.STDOUT)
        text = log.read_text(errors="replace")
        bad_axioms = set()
        for record in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text):
            bad_axioms |= {x.strip() for x in record.split(",")} - ALLOWED_AXIOMS
        ok = (proc.returncode == 0 and out.is_file() and sha(m.source) == m.digest
              and "sorryAx" not in text and "declaration uses 'sorry'" not in text
              and "error:" not in text and not bad_axioms)
        return {"name": n, "pass": ok, "source_sha256": m.digest,
                "olean_sha256": sha(out) if ok else None,
                "log": str(log.relative_to(run_dir)), "bad_printed_axioms": sorted(bad_axioms),
                "returncode": proc.returncode}
    done, pending, active = set(), set(needed), {}
    records = run_dir / "replay.jsonl"
    started = time.monotonic()
    with records.open("w") as f, ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready = sorted(n for n in pending if modules[n].deps <= done)
            for n in ready[:jobs - len(active)]:
                pending.remove(n)
                active[pool.submit(build, n)] = n
            require(bool(active), f"Unresolved local dependencies near {sorted(pending)[:10]}")
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in completed:
                n = active.pop(future)
                record = future.result()
                f.write(json.dumps(record) + "\n")
                f.flush()
                if not record["pass"]:
                    log = run_dir / record["log"]
                    print(log.read_text(errors="replace")[-6000:], file=sys.stderr)
                    raise RuntimeError(f"Replay failed for {n}; see {log}. Never counted as passed.")
                done.add(n)
                print(f"PASS {len(done)}/{len(needed)} {n}", flush=True)
    require(done == needed, "Incomplete replay")
    print(f"PASS {len(done)}/{len(needed)} audited source modules in {(time.monotonic()-started)/60:.1f} min.")
    print("Log and replay receipts:", run_dir)
    print("Named-declaration audit count is the frozen ledger, not a fresh count of #print output.")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, help="replication repository root")
    p.add_argument("--mathlib", type=Path, help="existing clean exact Mathlib checkout (default .replication/mathlib4)")
    p.add_argument("--output", type=Path, help="new output directory; must not exist")
    p.add_argument("--jobs", type=int, default=2, help="parallel Lean processes, default 2")
    p.add_argument("--check", action="store_true", help="only verify local immutable sources and dependency graph; no network")
    p.add_argument("--inventory", type=Path, help="write verified source/import inventory JSON")
    p.add_argument("--module", action="append", default=[], help="replay one named module plus all transitive local dependencies; repeatable")
    p.add_argument("--no-mathlib-cache", action="store_true",
                   help="build required official Mathlib source modules via Lake, instead of fetching prebuilt cache")
    a = p.parse_args()
    root = locate_root(a.root)
    modules, external = inventory(root)
    needed = select_closure(modules, a.module)
    if a.inventory:
        info = {"cycle": 1093, "lean_commit": LEAN_COMMIT, "mathlib_commit": MATHLIB_COMMIT,
                "recorded_declarations": NAMED_COUNT, "external_imports": sorted(external),
                "modules": [{"name": n, "source": str(m.source.relative_to(root)),
                             "sha256": m.digest, "local_imports": sorted(m.deps),
                             "external_imports": sorted(m.external)}
                            for n, m in sorted(modules.items())]}
        a.inventory.write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")
    print("Requested replay closure:", len(needed), "modules.", flush=True)
    if a.check:
        return
    require(a.jobs > 0, "--jobs must be positive")
    require(shutil.which("lean") and shutil.which("lake"),
            "Lean/Lake not in PATH. Install official Lean v4.26.0 via Elan (see README).")
    # Never inherit LEAN_PATH from unrelated builds or cloud-cache paths.
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.pop("MATHLIB_CACHE_DIR", None)
    check_lean(root, env)
    out_root = root / ".replication"
    run_dir = a.output.resolve() if a.output else out_root / (
        "replay-" + datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ"))
    run_dir.mkdir(parents=True, exist_ok=False)
    mathlib = a.mathlib.resolve() if a.mathlib else out_root / "mathlib4"
    mathmods = {e for n in needed for e in modules[n].external if e == "Mathlib" or e.startswith("Mathlib.")}
    lean_path = (setup_mathlib(mathlib, root, env, mathmods, a.no_mathlib_cache, run_dir)
                 if mathmods else "")
    if not mathmods:
        mathlib = root
    compile_modules(modules, needed, root, run_dir, mathlib, lean_path, env, a.jobs)

if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.CalledProcessError, OSError) as e:
        print("ERROR:", e, file=sys.stderr)
        sys.exit(1)
