import Erdos837.Split.Certificates.PathData

/-! Exact checks of the local value and the three first derivatives. -/
namespace Erdos837.Split.Certificate

set_option maxHeartbeats 1500000

theorem link06 : Link j06 j07 x06 (x06+c06*j07.t) c06 := by
  constructor <;> norm_num [j06, j07, x06, c06, x07, Zone, lo, hi, tiny, ρ, core]

theorem link07 : Link j07 j08 x07 (x07+c07*j08.t) c07 := by
  constructor <;> norm_num [j07, j08, x07, c07, x08, Zone, lo, hi, tiny, ρ, core]

theorem link08 : Link j08 j09 x08 (x08+c08*j09.t) c08 := by
  constructor <;> norm_num [j08, j09, x08, c08, x09, Zone, lo, hi, tiny, ρ, core]

theorem link09 : Link j09 j10 x09 (x09+c09*j10.t) c09 := by
  constructor <;> norm_num [j09, j10, x09, c09, x10, Zone, lo, hi, tiny, ρ, core]

theorem link10 : Link j10 j11 x10 (x10+c10*j11.t) c10 := by
  constructor <;> norm_num [j10, j11, x10, c10, x11, Zone, lo, hi, tiny, ρ, core]

theorem link11 : Link j11 j12 x11 (x11+c11*j12.t) c11 := by
  constructor <;> norm_num [j11, j12, x11, c11, x12, Zone, lo, hi, tiny, ρ, core]

end Erdos837.Split.Certificate
