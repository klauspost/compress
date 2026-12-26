import Zstd.Copy.Fn
import Zstd.Dec.Fn
/-! Which variants the decoder that decodes and executes sequences has. -/
namespace Zstd.Sync
/-- The loop refills its bits twice for each sequence, or once as in `Dec.Fills`, or it does so twice and copies no byte too many. -/
inductive Kind | two | one | safe
/-- What a variant is to the two parts. **Trusted**, as the contract uses it. -/
def fls : Kind → Dec.Fills | .one => .one | _ => .two
def slk : Kind → Copy.Slack | .safe => .exact | _ => .over
end Zstd.Sync
