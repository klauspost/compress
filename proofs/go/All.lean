import zstdgo.main
import zstdgo.join
import Bridge.Fill
import zstdgo.tables
import huffgo.dec
import Bridge.Huff1
import huffgo.dec4
import huffgo.readtable
import huffgo.weights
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
import fencgo.main
import fencgo.header
import treego.tree
import streamgo.four
import Bridge.WrittenFacts
import Bridge.FitFacts
import Bridge.Enc
import Bridge.Trusted
/-! Everything together. `readAndBuild` is the end of zstd's `readNCount`: if it returns no error, the table is the one of RFC 8878. It uses the
contract `fillDtable.trusted`, which `fillDtable.contract` proves of the assembly. -/
namespace zstdgo
theorem fseDecoder.readAndBuild.correct : fseDecoder.readAndBuild.spec := fseDecoder.readAndBuild.of fseDecoder.readNCount.correct
end zstdgo
/-- huff0's `appendHeader`, with fse's `Compress`. -/
theorem fencgo.huffTable.appendHeader'.correct : fencgo.huffTable.appendHeader'.spec := fencgo.huffTable.appendHeader'.of fencgo.Compress.correct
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
#print axioms huffgo.Scratch.fseWeights.contract
#print axioms fsego.Decompress.correct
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
#print axioms fencgo.Compress.correct
#print axioms fencgo.huffTable.appendHeader'.correct
#print axioms Zstd.Written.readBack
#print axioms treego.Scratch.buildCTableLog.correct
#print axioms streamgo.Scratch.compress1xDo.correct
#print axioms streamgo.Scratch.compress4X.correct
#print axioms zstdgo.fseDecoder.fillDtable.contract
#print axioms huffgo.Decoder.decompress1x_4b_main_loop_asm.contract
#print axioms huffgo.Decoder.decompress1x_8b_main_loop_asm.contract
#print axioms huffgo.Decoder.decompress1x_main_loop_asm.contract
#print axioms huffgo.Decoder.decompress4x_4b_main_loop_asm.contract
#print axioms huffgo.Decoder.decompress4x_8b_main_loop_asm.contract
#print axioms huffgo.Decoder.decompress4x_main_loop_asm.contract
#print axioms decgo.sequenceDecs.decodeAsm.contract
#print axioms decgo.executeSimpleAsm.contract
#print axioms decgo.sequenceDecs.decodeSyncAsm.contract
#print axioms encgo.encodeSeqsChunk.contract
