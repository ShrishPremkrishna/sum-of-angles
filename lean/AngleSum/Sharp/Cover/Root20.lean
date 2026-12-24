import AngleSum.Sharp.Cover.Part20_00
import AngleSum.Sharp.Cover.Part20_01
import AngleSum.Sharp.Cover.Part20_02
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Trial.Sharp
theorem b20_821 : Cover 2 false 1 ⟨⟨0,9223372036854775808⟩, ⟨0,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 1 b20_140 b20_537
theorem b20_822 : Cover 2 false 0 ⟨⟨0,18446744073709551616⟩, ⟨0,13835058055282163712⟩, ⟨0,18446744073709551616⟩⟩ := .split 0 b20_821 b20_820
theorem root20 : Cover 2 false 0 (start 2) := b20_822
end Trial.Sharp
