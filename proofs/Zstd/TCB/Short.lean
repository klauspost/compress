set_option autoImplicit false
/-! Short forms that the proofs use for terms. They are here because no file outside a folder `TCB` may add to what a term can look like: a trusted file could have the same text. No claim uses them. -/
namespace Zstd.Asm
notation "W32" => 4294967296
notation "W64" => 18446744073709551616
end Zstd.Asm
/-- An argument that is a hypothesis. -/
macro "a!" : term => `((by with_reducible assumption))
