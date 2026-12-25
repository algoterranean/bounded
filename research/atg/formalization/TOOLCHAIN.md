# Pinned Lean environment (cloud Linux x86_64)

Project pin unchanged: `leanprover/lean4:v4.26.0`.

Reinstall with `bash research/atg/formalization/install-lean426.sh` from anywhere inside the checkout or use the absolute script path. An optional argument chooses the toolchain installation folder. The script validates the official GitHub release SHA-256 before unpacking. Official release metadata: https://api.github.com/repos/leanprover/lean4/releases/tags/v4.26.0; asset name `lean-4.26.0-linux.tar.zst`, 502305727 bytes, SHA-256 `873c252b1c6b1392e5720ad8d5a137aabbe72c9f96a930fdb5a1dd1ddc5da454`.

Current checkout toolchain path (cloud only):
```sh
export PATH=/workspace/scratch/b5b7365c2bdb/.local/toolchains/lean-4.26.0-linux/bin:$PATH
lean --version
lake --version
```

Official archive verified and unpacked. Lean version 4.26.0, x86_64-unknown-linux-gnu, commit d8204c9fd894f91bbb2cdfec5912ec8196fd8562, Release. Lake 5.0.0-src+d8204c9. The local compressed release file remains in .local/toolchains; do not include the executable distribution in source archives. No global install or toolchain pin change was required.

A smoke test of the original root Lake project compiled through build task 87/2749 (no reported errors) before intentionally stopping to avoid consuming resources needed for simultaneous formalization. This is not a claim that the entire root package built. Separate ATG baseline kernel checks use the existing verify.py --lean section.

ATG baseline Lean-only verification completed successfully (exit 0, final `PASS all requested controls`), including all prior standalone files and temporary compiled imported dependencies specified by `verify.py`. Ran just its existing `if '--lean' in sys.argv` block using Python from `research/atg`, with the official Lean executable on PATH. This deliberately does not re-run the unrelated Python experiments. No `sorryAx` or error appeared; ordinary preexisting lint warnings remain.

Installer script rerun successfully against the existing official asset: checksum OK, exact Lean and Lake versions printed, no new download. Correct shell parameter expansion verified on this host.
