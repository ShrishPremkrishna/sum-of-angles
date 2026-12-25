import AngleSum.Bent.Cover.Part11_00
import AngleSum.Bent.Cover.Part11_01
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Bent
theorem b11_3041 : Cover 1 true 1 ⟨⟨0,9223372036854775808⟩, ⟨13835058055282163712,18446744073709551616⟩, ⟨4611686018427387904,18446744073709551616⟩⟩ := .split 1 b11_1342 b11_2833
theorem b11_3042 : Cover 1 true 0 ⟨⟨0,18446744073709551616⟩, ⟨13835058055282163712,18446744073709551616⟩, ⟨4611686018427387904,18446744073709551616⟩⟩ := .split 0 b11_3041 b11_3040
theorem root11 : Cover 1 true 0 (start 1) := b11_3042
end Trial.Bent
