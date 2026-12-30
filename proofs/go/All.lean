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
import encgo.norm
import encgo.count
import encgo.choose
import encgo.codes
import encgo.bits
import encgo.header
import encgo.stream
import encgo.tables
import encgo.lits
import encgo.blocks
import encgo.block
import encgo.whole
import encgo.file
import encgo.huff0
import encgo.dicts
import encgo.dictcall
import encgo.new
import fencgo.main
import fencgo.header
import treego.tree
import streamgo.four
import Bridge.PackedFacts
import packgo.call
import packgo.calls
import Bridge.WrittenFacts
import Bridge.FrontFacts
import Bridge.OneBlock
import Bridge.FileFacts
import Bridge.WholeFacts
import Bridge.DictFacts
import Bridge.UpstreamFile
import Bridge.UpstreamRead
import Bridge.FitFacts
import Bridge.Enc
import Bridge.Contracts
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
#print axioms huffgo.Scratch.fseWeights.possible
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
#print axioms encgo.fseEncoder.normalizeCountMax.correct
#print axioms encgo.blockEnc.genCodes.correct
#print axioms encgo.blockEnc.chooseComp.correct
#print axioms encgo.fseEncoder.setBits.correct
#print axioms encgo.fseEncoder.writeCount.correct
#print axioms encgo.encodeStream.correct
#print axioms encgo.blockEnc.encodeTables.correct
#print axioms encgo.blockEnc.encodeLiterals.correct
#print axioms encgo.blockEnc.encodeLits.correct
#print axioms encgo.blockEnc.encodeRawTo.correct
#print axioms encgo.blockEnc.encodeRLE.correct
#print axioms encgo.blockEnc.encodeBlock.correct
#print axioms encgo.blockEnc.encode.correct
#print axioms encgo.encodeAll.correct
#print axioms encgo.loadDict.correct
#print axioms encgo.encodeNew.correct
#print axioms encgo.huff0_possible
#print axioms encgo.dict_possible
#print axioms Zstd.Enc.fits_of
#print axioms fencgo.Compress.correct
#print axioms fencgo.huffTable.appendHeader'.correct
#print axioms Zstd.Written.readBack
#print axioms Zstd.Written.assumed
#print axioms Zstd.Written.oneFrame
#print axioms Zstd.Written.oneFile
#print axioms treego.Scratch.buildCTableLog.correct
#print axioms streamgo.Scratch.compress1xDo.correct
#print axioms streamgo.Scratch.compress4X.correct
#print axioms packgo.Compress1X.correct
#print axioms packgo.Compress4X.correct
#print axioms packgo.Scratch.RestorePrevTable.correct
#print axioms packgo.Scratch.TransferCTable.correct
#print axioms packgo.calls_possible
#print axioms packgo.Scratch.buildCTableLog.contract
#print axioms packgo.Scratch.write.contract
#print axioms packgo.Scratch.compressor.contract
#print axioms Zstd.Written.packedBack
#print axioms Zstd.Written.oneFront
#print axioms Zstd.Written.limits
#print axioms Zstd.Written.oneBlock
#print axioms Zstd.Written.returned
#print axioms Zstd.Upstream.decoded
#print axioms Zstd.Upstream.agrees
#print axioms Zstd.Upstream.fronted
#print axioms Zstd.Upstream.decompresses
#print axioms Zstd.Upstream.describes
#print axioms Zstd.Upstream.unpacks
#print axioms Zstd.Written.chain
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
#print axioms encgo.huff0Compress1X.contract
#print axioms encgo.huff0Compress4X.contract
#print axioms encgo.huff0Scratch.RestorePrevTable.contract
#print axioms encgo.huff0Scratch.TransferCTable.contract
#print axioms encgo.huff0ReadTable.contract
#print axioms encgo.decoded.readNCount.contract
