# C2697–2704 recovery

Warm restored at previous head 10d02f9e635c2bd2595664cbc3c16ff8089e108d, toolchain 4.26 and 4.37 with historic caches and original Oliveira clone. Prior dirty A2694 diagnostics preserved by A2702 and original sealed logs restored. Use earlier C2689_C2696/RECOVERY.md and C2665_C2672/RECOVERY.md for pinned public base, historic prerequisite, toolchain and exact PA/Oliveira archives; no public push. New verified object archives:

- R2697-core-checked-oleans.tar.zst, backing file_000000008d2c9212814d55807825a7cf, SHA256 b1cf0a603f8bbb7b4ecca0730b53c5d415370867159e64a8c23617c5ae4e94c7 (3 checked core modules).
- L2701-checked-oleans.tar.zst, backing file_00000000a2c4921282f00362c9b3e397, SHA256 7f6a1425d8edc84189bc3f1f7b7fb7cce5ce2bb940f38c0646f175bdc501a408 (six verified modules).

Verify hashes and relative archive paths before extraction, avoid replacing source or duplicated /tmp caches. Additional source results and role manifests are in this private loop. Recover the incremental bundle from the next saved automation prompt.
- R2697-final-checked-oleans.tar.zst supersedes core, backing file_000000001f989212a5d30e706885ddaf, SHA256 7d44acb83a0f27344e6f292a1cb338f33531585b24a676b8a935f98ef9ecc361 (4 checked modules).
- L2701-classical-checked-oleans.tar.zst backing file_00000000f7849212a5d92764b20121dd SHA256 71e5501b0fb6ff995702a13a55a7f3abac2081018a43e47ed08f23bc0e15f93e.
- L2701-plus-checked-oleans.tar.zst backing file_0000000055d49212ad429a2c19be8b3d SHA256 0d9850caec964409ae12628a4df1be23ca5cf8abb96eff0635a0ad66cf0bb973.
- R2697-all-checked-oleans.tar.zst supersedes final/core (5 verified source/objects), backing file_00000000b7ec9212be32e9f16fccf7c9 SHA256 87f70faee3f79cc5a11b2c25034b3d76802d66ce162fcecc37e4917ce46a4c6b. Includes literal PV swap witness wrapper.
