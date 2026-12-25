import AngleSum.Bent.Cover.Part20_00
import AngleSum.Bent.Cover.Part20_01
import AngleSum.Bent.Cover.Part20_02
import AngleSum.Bent.Cover.Part20_03
import AngleSum.Bent.Cover.Part20_04
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Bent
theorem b20_5991 : Cover 2 false 2 ⟨⟨0,9223372036854775808⟩, ⟨0,6917529027641081856⟩, ⟨0,18446744073709551616⟩⟩ := .split 2 b20_1218 b20_2455
theorem b20_5992 : Cover 2 false 2 ⟨⟨0,9223372036854775808⟩, ⟨6917529027641081856,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 2 b20_4028 b20_5297
theorem b20_5993 : Cover 2 false 1 ⟨⟨0,9223372036854775808⟩, ⟨0,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 1 b20_5991 b20_5992
theorem b20_5994 : Cover 2 false 0 ⟨⟨0,18446744073709551616⟩, ⟨0,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 0 b20_5993 b20_5990
theorem root20 : Cover 2 false 0 (start 2) := b20_5994
end Trial.Bent
