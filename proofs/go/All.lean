import zstdgo.main
import zstdgo.join
import Bridge.Fill
import huffgo.dec
import Bridge.Huff1
import huffgo.dec4
import Bridge.Huff4
/-! Everything together. `readAndBuild` is the end of zstd's `readNCount`: if it returns no error, the table is the one of RFC 8878. It trusts
`fillDtable.trusted`, which is what `fillDtable_amd64` and `fillDtable_arm64` prove of the assembly. -/
namespace zstdgo
theorem fseDecoder.readAndBuild.correct : fseDecoder.readAndBuild.spec := fseDecoder.readAndBuild.of fseDecoder.readNCount.correct
end zstdgo
#print axioms zstdgo.fseDecoder.readAndBuild.correct
#print axioms zstdgo.fillDtable_possible
#print axioms zstdgo.fillDtable_amd64
#print axioms zstdgo.fillDtable_arm64
#print axioms huffgo.Decoder.Decompress1X.correct
#print axioms huffgo.loop_possible
#print axioms huffgo.loop_amd64
#print axioms huffgo.loop_arm64
#print axioms huffgo.Decoder.Decompress4X.correct
#print axioms huffgo.loop4_possible
#print axioms huffgo.loop4_amd64
#print axioms huffgo.loop4_arm64
