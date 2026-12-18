import Erdos837.Twin.Certificates.PathData

/-! Exact checks of the local value and the four first derivatives. -/
namespace Erdos837.Twin.Certificate

set_option maxHeartbeats 3000000

theorem link12 : Link j12 j13 d12
    (1-d12-x12-(x12+c12*j13.t)-c12) x12 (x12+c12*j13.t) c12 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j12, j13, d12, x12, c12, d13, Zone, abs_le, tiny, ρ, core, marginal]

theorem link13 : Link j13 j14 d13
    (1-d13-x13-(x13+c13*j14.t)-c13) x13 (x13+c13*j14.t) c13 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j13, j14, d13, x13, c13, d14, Zone, abs_le, tiny, ρ, core, marginal]

theorem link14 : Link j14 j15 d14
    (1-d14-x14-(x14+c14*j15.t)-c14) x14 (x14+c14*j15.t) c14 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j14, j15, d14, x14, c14, d15, Zone, abs_le, tiny, ρ, core, marginal]

theorem link15 : Link j15 j16 d15
    (1-d15-x15-(x15+c15*j16.t)-c15) x15 (x15+c15*j16.t) c15 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j15, j16, d15, x15, c15, d16, Zone, abs_le, tiny, ρ, core, marginal]

theorem link16 : Link j16 j17 d16
    (1-d16-x16-(x16+c16*j17.t)-c16) x16 (x16+c16*j17.t) c16 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j16, j17, d16, x16, c16, d17, Zone, abs_le, tiny, ρ, core, marginal]

theorem link17 : Link j17 j18 d17
    (1-d17-x17-(x17+c17*j18.t)-c17) x17 (x17+c17*j18.t) c17 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j17, j18, d17, x17, c17, Zone, abs_le, tiny, ρ, core, marginal]

end Erdos837.Twin.Certificate
