import AngleSum.Bent.Cover.Part10_00
import AngleSum.Bent.Cover.Part10_01
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Bent
theorem b10_2601 : Cover 1 false 1 ⟨⟨0,9223372036854775808⟩, ⟨13835058055282163712,18446744073709551616⟩, ⟨4611686018427387904,18446744073709551616⟩⟩ := .split 1 b10_1114 b10_2367
theorem b10_2602 : Cover 1 false 0 ⟨⟨0,18446744073709551616⟩, ⟨13835058055282163712,18446744073709551616⟩, ⟨4611686018427387904,18446744073709551616⟩⟩ := .split 0 b10_2601 b10_2600
theorem root10 : Cover 1 false 0 (start 1) := b10_2602
end Trial.Bent
