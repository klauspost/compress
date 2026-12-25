import zstdgo.main
import zstdgo.join
import Bridge.Fill
import zstdgo.tables
import huffgo.dec
import Bridge.Huff1
import huffgo.dec4
import huffgo.readtable
import Bridge.Huff4
import decgo.start
import decgo.decode
import Bridge.Dec
import decgo.execute
import Bridge.Exe
import decgo.sync
import Bridge.Sync
import encgo.main
import encgo.ctable
import Bridge.FitFacts
import Bridge.Enc
/-! Everything together. `readAndBuild` is the end of zstd's `readNCount`: if it returns no error, the table is the one of RFC 8878. It trusts
`fillDtable.trusted`, which is what `fillDtable_amd64` and `fillDtable_arm64` prove of the assembly. -/
namespace zstdgo
theorem fseDecoder.readAndBuild.correct : fseDecoder.readAndBuild.spec := fseDecoder.readAndBuild.of fseDecoder.readNCount.correct
end zstdgo
#print axioms zstdgo.fseDecoder.readAndBuild.correct
#print axioms zstdgo.fillDtable_possible
#print axioms zstdgo.fillDtable_amd64
#print axioms zstdgo.fillDtable_arm64
#print axioms zstdgo.meanings.correct
#print axioms zstdgo.fseDecoder.rle.correct
#print axioms zstdgo.predefined.correct
#print axioms huffgo.Decoder.Decompress1X.correct
#print axioms huffgo.loop_possible
#print axioms huffgo.loop_amd64
#print axioms huffgo.loop_arm64
#print axioms huffgo.Decoder.Decompress4X.correct
#print axioms huffgo.loop4_possible
#print axioms huffgo.loop4_amd64
#print axioms huffgo.loop4_arm64
#print axioms huffgo.ReadTable.correct
#print axioms decgo.sequenceDecs.initialize.correct
#print axioms decgo.bitReader.init.correct
#print axioms decgo.sequenceDecs.decode.correct
#print axioms decgo.decode_amd64
#print axioms decgo.decode_arm64
#print axioms decgo.sequenceDecs.executeSimple.correct
#print axioms decgo.executes
#print axioms decgo.execute_amd64
#print axioms decgo.execute_arm64
#print axioms decgo.sequenceDecs.decodeSyncSimple.correct
#print axioms decgo.decodeSync_amd64
#print axioms decgo.decodeSync_arm64
#print axioms encgo.encodeSeqs.correct
#print axioms encgo.encode_amd64
#print axioms encgo.encode_arm64
#print axioms encgo.fseEncoder.buildCTable.correct
#print axioms Zstd.Enc.fits_of
