import PaperII
open ATG.PaperII
def toBits3509 (b:ByteArray):Word:=b.data.toList.map (· == 1)
#eval do
  let D:="research/atg/continuation/C3505_C3512/R3509/"
  let F:=toBits3509 (←IO.FS.readBinFile (D++"sample.raw.bits"))
  let good:=toBits3509 (←IO.FS.readBinFile (D++"sample.val.bits"))
  let bad:=toBits3509 (←IO.FS.readBinFile (D++"sample.bad.bits"))
  unless RawParser.verify F good do throw (IO.userError "actual factor witness rejected")
  if RawParser.verify F bad then throw (IO.userError "actual false root accepted")
  IO.println s!"actual historical factor fixture PASS raw {F.length}, witness {good.length}; changed tag rejected"
