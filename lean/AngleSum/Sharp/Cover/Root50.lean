import AngleSum.Sharp.Cover.Part50_00
import AngleSum.Sharp.Cover.Part50_01
import AngleSum.Sharp.Cover.Part50_02
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Sharp
theorem b50_959 : Cover 5 false 1 ⟨⟨0,9223372036854775808⟩, ⟨0,18446744073709551616⟩, ⟨0,18446744073709551616⟩⟩ := .split 1 b50_214 b50_705
theorem b50_960 : Cover 5 false 0 ⟨⟨0,18446744073709551616⟩, ⟨0,18446744073709551616⟩, ⟨0,18446744073709551616⟩⟩ := .split 0 b50_959 b50_958
theorem root50 : Cover 5 false 0 (start 5) := b50_960
end Trial.Sharp
