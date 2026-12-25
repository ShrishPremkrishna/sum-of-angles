import AngleSum.Bent.Cover.Part51_00
import AngleSum.Bent.Cover.Part51_01
import AngleSum.Bent.Cover.Part51_02
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Bent
theorem b51_3228 : Cover 5 true 2 ⟨⟨0,9223372036854775808⟩, ⟨9223372036854775808,18446744073709551616⟩, ⟨0,18446744073709551616⟩⟩ := .split 2 b51_2667 b51_3018
theorem b51_3229 : Cover 5 true 1 ⟨⟨0,9223372036854775808⟩, ⟨0,18446744073709551616⟩, ⟨0,18446744073709551616⟩⟩ := .split 1 b51_1068 b51_3228
theorem b51_3230 : Cover 5 true 0 ⟨⟨0,18446744073709551616⟩, ⟨0,18446744073709551616⟩, ⟨0,18446744073709551616⟩⟩ := .split 0 b51_3229 b51_3227
theorem root51 : Cover 5 true 0 (start 5) := b51_3230
end Trial.Bent
