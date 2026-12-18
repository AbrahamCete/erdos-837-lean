import Erdos837.Twin.Base

/-!
The constant quadratic forms used in the Taylor bounds on the two
transmitting boxes. The last deviation is eliminated by the mass equation.
-/

namespace Erdos837.Twin.Certificate

theorem step_psd (d z x v c : ℝ) (hs : d+z+x+v+c = 0) :
    0.171*d*z + 0.21*z*v + 0.173*d*v +
    0.241*d*z + 0.21*z*c + 0.173*d*c +
    0.241*d*x + 0.21*x*c + 0.205*d*c +
    0.173*x*v + 0.205*v*z + 0.171*x*z +
    0.241*x*v + 0.205*v*c + 0.171*x*c +
    0.034*c^2 + 0.0065*(v-x)^2 + 0.02*d^2 +
    0.018*(d^2+z^2+x^2+v^2+c^2) ≤ 0 := by
  rw [show c = -(d+z+x+v) by linarith]
  linarith only [sq_nonneg (32*d + 4*z + 23*x + 17*v),
    sq_nonneg (1084*z + 1057*x - 569*v),
    sq_nonneg (29143*x - 125*v),
    sq_nonneg (v)]

theorem selector_psd (u b z x v c : ℝ) (hs : u+b+z+x+v+c = 0) :
    0.170270*x*u + 0.181460*u*z + 0.026841*x*z +
    0.143429*u*b + 0.026841*b*v + 0.232290*u*v +
    0.143429*x*z + 0.181460*z*v + 0.170270*x*v +
    0.143429*b*z + 0.232290*z*v + 0.170270*b*v +
    0.245710*x*b + 0.181460*b*c + 0.232290*x*c +
    0.245710*u*b + 0.026841*b*c + 0.232290*u*c +
    0.245710*b*z + 0.232290*z*c + 0.170270*b*c +
    0.245710*x*v + 0.181460*v*c + 0.143429*x*c +
    0.034*c^2 + 0.0065*(v-x)^2 + 0.0015*(u^2+b^2+z^2+x^2+v^2+c^2) ≤ 0 := by
  rw [show c = -(u+b+z+x+v) by linarith]
  linarith only [sq_nonneg (390580*u + 150722*b + 212120*z + 366739*x + 110460*v),
    sq_nonneg (122052240538*b + 13448924060*z + 57817180421*x + 48684680740*v),
    sq_nonneg (1634227109271968*z + 823512062875647*x - 967016284855854*v),
    sq_nonneg (10241536638878653*x - 5380991325009898*v),
    sq_nonneg (v)]

end Erdos837.Twin.Certificate
