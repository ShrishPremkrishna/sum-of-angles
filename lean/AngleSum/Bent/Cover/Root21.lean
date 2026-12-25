import AngleSum.Bent.Cover.Part21_00
import AngleSum.Bent.Cover.Part21_01
import AngleSum.Bent.Cover.Part21_02
import AngleSum.Bent.Cover.Part21_03
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Bent
theorem b21_5027 : Cover 2 true 2 ⟨⟨0,9223372036854775808⟩, ⟨0,6917529027641081856⟩, ⟨0,18446744073709551616⟩⟩ := .split 2 b21_1086 b21_2133
theorem b21_5028 : Cover 2 true 2 ⟨⟨0,9223372036854775808⟩, ⟨6917529027641081856,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 2 b21_3380 b21_4605
theorem b21_5029 : Cover 2 true 1 ⟨⟨0,9223372036854775808⟩, ⟨0,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 1 b21_5027 b21_5028
theorem b21_5030 : Cover 2 true 0 ⟨⟨0,18446744073709551616⟩, ⟨0,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 0 b21_5029 b21_5026
theorem root21 : Cover 2 true 0 (start 2) := b21_5030
end Trial.Bent
