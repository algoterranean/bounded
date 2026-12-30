import ByteCore2561
open EFNative2545
#eval do
  let raw ← IO.FS.readBinFile "tiny.raw.bits"
  let ef ← IO.FS.readBinFile "tiny.ef.bits"
  let h1:=checkEF raw ef
  let h2:=checkFactored raw ef
  if h1 != h2 || h1.isNone then throw (IO.userError "positive fixture mismatch")
  if (checkFactored raw (ef.extract 0 (ef.size-1))).isSome then throw (IO.userError "truncated EF accepted")
  IO.println s!"original and factored agree {repr h1}; raw {raw.size} proof {ef.size}; truncated rejected"
