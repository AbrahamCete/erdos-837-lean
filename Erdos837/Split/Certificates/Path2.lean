import Erdos837.Split.Certificates.PathData

/-! Exact checks of the local value and the three first derivatives. -/
namespace Erdos837.Split.Certificate

set_option maxHeartbeats 1500000

theorem link12 : Link j12 j13 x12 (x12+c12*j13.t) c12 := by
  constructor <;> norm_num [j12, j13, x12, c12, x13, Zone, lo, hi, tiny, ρ, core]

theorem link13 : Link j13 j14 x13 (x13+c13*j14.t) c13 := by
  constructor <;> norm_num [j13, j14, x13, c13, x14, Zone, lo, hi, tiny, ρ, core]

theorem link14 : Link j14 j15 x14 (x14+c14*j15.t) c14 := by
  constructor <;> norm_num [j14, j15, x14, c14, x15, Zone, lo, hi, tiny, ρ, core]

theorem link15 : Link j15 j16 x15 (x15+c15*j16.t) c15 := by
  constructor <;> norm_num [j15, j16, x15, c15, x16, Zone, lo, hi, tiny, ρ, core]

theorem link16 : Link j16 j17 x16 (x16+c16*j17.t) c16 := by
  constructor <;> norm_num [j16, j17, x16, c16, x17, Zone, lo, hi, tiny, ρ, core]

theorem link17 : Link j17 j18 x17 (x17+c17*j18.t) c17 := by
  constructor <;> norm_num [j17, j18, x17, c17, x18, Zone, lo, hi, tiny, ρ, core]

end Erdos837.Split.Certificate
