import Erdos837.Twin.Certificates.PathData

/-! Exact checks of the local value and the four first derivatives. -/
namespace Erdos837.Twin.Certificate

set_option maxHeartbeats 3000000

theorem link00 : Link j00 j01 d00
    (1-d00-x00-(x00+c00*j01.t)-c00) x00 (x00+c00*j01.t) c00 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j00, j01, d00, x00, c00, d01, Zone, abs_le, tiny, ρ, core, marginal]

theorem link01 : Link j01 j02 d01
    (1-d01-x01-(x01+c01*j02.t)-c01) x01 (x01+c01*j02.t) c01 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j01, j02, d01, x01, c01, d02, Zone, abs_le, tiny, ρ, core, marginal]

theorem link02 : Link j02 j03 d02
    (1-d02-x02-(x02+c02*j03.t)-c02) x02 (x02+c02*j03.t) c02 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j02, j03, d02, x02, c02, d03, Zone, abs_le, tiny, ρ, core, marginal]

theorem link03 : Link j03 j04 d03
    (1-d03-x03-(x03+c03*j04.t)-c03) x03 (x03+c03*j04.t) c03 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j03, j04, d03, x03, c03, d04, Zone, abs_le, tiny, ρ, core, marginal]

theorem link04 : Link j04 j05 d04
    (1-d04-x04-(x04+c04*j05.t)-c04) x04 (x04+c04*j05.t) c04 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j04, j05, d04, x04, c04, d05, Zone, abs_le, tiny, ρ, core, marginal]

theorem link05 : Link j05 j06 d05
    (1-d05-x05-(x05+c05*j06.t)-c05) x05 (x05+c05*j06.t) c05 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j05, j06, d05, x05, c05, d06, Zone, abs_le, tiny, ρ, core, marginal]

end Erdos837.Twin.Certificate
