import Erdos837.Intervals.Base

/-!
# Near the two pure vertices

Assign the thirteen triples to distinct pairs avoiding the large coordinate.
This bounds the undecorated score by half the square of the remaining mass.
-/

namespace Erdos837.Intervals

variable {x y z u v a b : ℝ}

private theorem triple_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 1) :
    x*y*z ≤ x*y := mul_le_of_le_one_right (mul_nonneg hx hy) hz

private theorem near_bound (h : 0.9 ≤ x) (hx : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1-x) (hz : 0 ≤ z) (hz' : z ≤ 1-x) :
    (1-x)^2/2 + Twin.A₁*z^3 + P₀*(x^3+y^3) ≤ P₀ := by
  have hc : (1-x)^2 ≤ P₀*(1-x^3) := by
    have hg : 1-x ≤ P₀*(1+x+x^2) := by unfold P₀; nlinarith
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hx)]
  have he : (1-x)^3 ≤ (1-x)^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  unfold Twin.A₁ P₀ at *
  linarith only [hc,he,pow_le_pow_left₀ hy hy' 3,pow_le_pow_left₀ hz hz' 3,sq_nonneg (1-x)]

private theorem near_x (hf : Slots x y z u v a b) (h : 0.9 ≤ x) :
    core x y z u v a b + Twin.A₁*z^3 + P₀*(x^3+y^3) ≤ P₀ := by
  obtain ⟨hx,hy,hz,hu,hv,ha,hb,hs⟩ := hf
  have hx1 : x ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc : core x y z u v a b ≤ (1-x)^2/2 := by
    rw [show 1-x = y+z+u+v+a+b by linarith]
    unfold core
    linarith only [triple_le hy hv hx1,
      triple_le hz hv hx1,
      triple_le hy ha hx1,
      triple_le hy hu ha1,
      triple_le hz ha hv1,
      triple_le hu ha hv1,
      triple_le hy hz hb1,
      triple_le hu hb hx1,
      triple_le hz hu hb1,
      triple_le hy hb hv1,
      triple_le hu hv hb1,
      triple_le ha hb hx1,
      triple_le hz hb ha1,
      sq_nonneg y,
      sq_nonneg z,
      sq_nonneg u,
      sq_nonneg v,
      sq_nonneg a,
      mul_nonneg ha hv,
      sq_nonneg b,
      mul_nonneg hb hv]
  have hi := near_bound h (by linarith) hy (show y ≤ 1-x by linarith) hz
    (show z ≤ 1-x by linarith)
  linarith only [hc,hi]

private theorem near_y (hf : Slots x y z u v a b) (h : 0.9 ≤ y) :
    core x y z u v a b + Twin.A₁*z^3 + P₀*(x^3+y^3) ≤ P₀ := by
  obtain ⟨hx,hy,hz,hu,hv,ha,hb,hs⟩ := hf
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hz1 : z ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc : core x y z u v a b ≤ (1-y)^2/2 := by
    rw [show 1-y = x+z+u+v+a+b by linarith]
    unfold core
    linarith only [triple_le hx hv hy1,
      triple_le hz hv hx1,
      triple_le hx ha hy1,
      triple_le hu ha hy1,
      triple_le hz ha hv1,
      triple_le hu hv ha1,
      triple_le hz hb hy1,
      triple_le hx hu hb1,
      triple_le hz hu hb1,
      triple_le hv hb hy1,
      triple_le hu hb hv1,
      triple_le hx hb ha1,
      triple_le ha hb hz1,
      sq_nonneg x,
      mul_nonneg hx hz,
      sq_nonneg z,
      sq_nonneg u,
      sq_nonneg v,
      sq_nonneg a,
      mul_nonneg ha hv,
      sq_nonneg b]
  have hi := near_bound h (by linarith) hx (show x ≤ 1-y by linarith) hz
    (show z ≤ 1-y by linarith)
  linarith only [hc,hi]

theorem corner (hf : Slots x y z u v a b) (h : 0.9 ≤ x ∨ 0.9 ≤ y) :
    core x y z u v a b + Twin.A₁*z^3 + P₀*(x^3+y^3) ≤ P₀ :=
  h.elim (near_x hf) (near_y hf)

end Erdos837.Intervals
