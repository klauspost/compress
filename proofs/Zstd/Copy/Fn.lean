import Zstd.Huff.Fn
/-! Which variants the functions that copy sequences have. -/
namespace Zstd.Copy
/-- Whether a copy may write up to 32 bytes too many, and read as many, or none. -/
inductive Slack | over | exact
/-- How many bytes behind the literals a function may read, and behind the output write. **Trusted.** -/
def Slack.n : Slack → Nat | .over => 32 | .exact => 0
end Zstd.Copy
