import Erdos837.Twin.Certificates.PathData

/-! Exact checks of the local value and the four first derivatives. -/
namespace Erdos837.Twin.Certificate

set_option maxHeartbeats 3000000

theorem link06 : Link j06 j07 d06
    (1-d06-x06-(x06+c06*j07.t)-c06) x06 (x06+c06*j07.t) c06 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j06, j07, d06, x06, c06, d07, Zone, abs_le, tiny, ρ, core, marginal]

theorem link07 : Link j07 j08 d07
    (1-d07-x07-(x07+c07*j08.t)-c07) x07 (x07+c07*j08.t) c07 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j07, j08, d07, x07, c07, d08, Zone, abs_le, tiny, ρ, core, marginal]

theorem link08 : Link j08 j09 d08
    (1-d08-x08-(x08+c08*j09.t)-c08) x08 (x08+c08*j09.t) c08 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j08, j09, d08, x08, c08, d09, Zone, abs_le, tiny, ρ, core, marginal]

theorem link09 : Link j09 j10 d09
    (1-d09-x09-(x09+c09*j10.t)-c09) x09 (x09+c09*j10.t) c09 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j09, j10, d09, x09, c09, d10, Zone, abs_le, tiny, ρ, core, marginal]

theorem link10 : Link j10 j11 d10
    (1-d10-x10-(x10+c10*j11.t)-c10) x10 (x10+c10*j11.t) c10 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j10, j11, d10, x10, c10, d11, Zone, abs_le, tiny, ρ, core, marginal]

theorem link11 : Link j11 j12 d11
    (1-d11-x11-(x11+c11*j12.t)-c11) x11 (x11+c11*j12.t) c11 := by
  constructor
  all_goals try apply Admissible.mk
  all_goals norm_num [j11, j12, d11, x11, c11, d12, Zone, abs_le, tiny, ρ, core, marginal]

end Erdos837.Twin.Certificate
