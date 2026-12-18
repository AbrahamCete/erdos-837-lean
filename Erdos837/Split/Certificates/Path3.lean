import Erdos837.Split.Certificates.PathData

/-! Exact checks of the local value and the three first derivatives. -/
namespace Erdos837.Split.Certificate

set_option maxHeartbeats 1500000

theorem link18 : Link j18 j19 x18 (x18+c18*j19.t) c18 := by
  constructor <;> norm_num [j18, j19, x18, c18, x19, Zone, lo, hi, tiny, ρ, core]

theorem link19 : Link j19 j20 x19 (x19+c19*j20.t) c19 := by
  constructor <;> norm_num [j19, j20, x19, c19, x20, Zone, lo, hi, tiny, ρ, core]

theorem link20 : Link j20 j21 x20 (x20+c20*j21.t) c20 := by
  constructor <;> norm_num [j20, j21, x20, c20, x21, Zone, lo, hi, tiny, ρ, core]

theorem link21 : Link j21 j22 x21 (x21+c21*j22.t) c21 := by
  constructor <;> norm_num [j21, j22, x21, c21, x22, Zone, lo, hi, tiny, ρ, core]

theorem link22 : Link j22 j23 x22 (x22+c22*j23.t) c22 := by
  constructor <;> norm_num [j22, j23, x22, c22, Zone, lo, hi, tiny, ρ, core]

end Erdos837.Split.Certificate
