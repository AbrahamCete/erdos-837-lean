import Erdos837.Split.Certificates.PathData

/-! Exact checks of the local value and the three first derivatives. -/
namespace Erdos837.Split.Certificate

set_option maxHeartbeats 1500000

theorem link00 : Link j00 j01 x00 (x00+c00*j01.t) c00 := by
  constructor <;> norm_num [j00, j01, x00, c00, x01, Zone, lo, hi, tiny, ρ, core]

theorem link01 : Link j01 j02 x01 (x01+c01*j02.t) c01 := by
  constructor <;> norm_num [j01, j02, x01, c01, x02, Zone, lo, hi, tiny, ρ, core]

theorem link02 : Link j02 j03 x02 (x02+c02*j03.t) c02 := by
  constructor <;> norm_num [j02, j03, x02, c02, x03, Zone, lo, hi, tiny, ρ, core]

theorem link03 : Link j03 j04 x03 (x03+c03*j04.t) c03 := by
  constructor <;> norm_num [j03, j04, x03, c03, x04, Zone, lo, hi, tiny, ρ, core]

theorem link04 : Link j04 j05 x04 (x04+c04*j05.t) c04 := by
  constructor <;> norm_num [j04, j05, x04, c04, x05, Zone, lo, hi, tiny, ρ, core]

theorem link05 : Link j05 j06 x05 (x05+c05*j06.t) c05 := by
  constructor <;> norm_num [j05, j06, x05, c05, x06, Zone, lo, hi, tiny, ρ, core]

end Erdos837.Split.Certificate
