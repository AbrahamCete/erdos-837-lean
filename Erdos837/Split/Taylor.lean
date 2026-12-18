import Erdos837.Split.Chain

/-!
# A uniform Taylor majorant on the transmitting box

The cubic is expanded exactly. Off-diagonal errors are bounded using
squares, and the remaining constant quadratic form is positive definite.
The center need not be stationary: explicit bounds on its residuals
are part of each certificate.
-/

noncomputable section
namespace Erdos837.Split

structure Jet where
  t : ℝ
  a : ℝ
  b : ℝ

def Jet.quad (j : Jet) (t : ℝ) :=
  j.a + j.b*(t-j.t) + 0.03*(t-j.t)^2

def ρ : ℝ := 1/10^34

def tiny (z : ℝ) := -ρ ≤ z ∧ z ≤ ρ

/-- A transition from a parent expansion to its child expansion. -/
structure Link (j k : Jet) (x v c : ℝ) : Prop where
  zone : Zone j.t
  childZone : Zone k.t
  xlo : 0.305 ≤ x
  xhi : x ≤ 0.31
  vlo : 0.228 ≤ v
  vhi : v ≤ 0.232
  clo : 0.345 ≤ c
  chi : c ≤ 0.35
  next : v-x = c*k.t
  valLo : 0 ≤ k.a
  valHi : k.a ≤ 0.041
  slopeLo : 0 ≤ k.b
  slopeHi : k.b ≤ 0.002
  slope : j.b = (x+j.t)^2/9
  height : tiny (core x v c (1-x-v-c) + c^3*k.a + (x+j.t)^3/27 - j.a)
  rx : tiny (c*(1-2*x-c)-v^2/4+j.b-c^2*k.b)
  rv : tiny ((2*(1-x-v-c)*v-v^2)/4+c^2*k.b)
  rc : tiny (x*(1-x-2*c)-v^2/4+3*c^2*k.a-c^2*k.t*k.b)

theorem Link.active {j k : Jet} {x v c : ℝ} (h : Link j k x v c) :
    Feasible x v c (1-x-v-c) ∧ Active x v c ∧ angle x v c = k.t := by
  have he : angle x v c = k.t := by
    exact (div_eq_iff (show c ≠ 0 by linarith [h.clo])).mpr (h.next.trans (mul_comm _ _))
  refine ⟨⟨by linarith [h.xlo], by linarith [h.vlo], by linarith [h.clo], ?_, by ring⟩,
    ⟨by linarith [h.xlo], by linarith [h.xhi], by linarith [h.clo], by linarith [h.chi],
      he.symm ▸ h.childZone⟩, he⟩
  linarith [h.xhi,h.vhi,h.chi]

private theorem mixed {z b : ℝ} (hz : -b ≤ z) (hz' : z ≤ b) (hb : 0 ≤ b) (x y : ℝ) :
    z*x*y ≤ b/2*(x^2+y^2) := by
  rcases le_total (x*y) 0 with h|h
  · linarith only [mul_le_mul_of_nonpos_right hz h, mul_nonneg hb (sq_nonneg (x+y))]
  · linarith only [mul_le_mul_of_nonneg_right hz' h, mul_nonneg hb (sq_nonneg (x-y))]

private theorem bonus_taylor {j k : Jet} {x₀ v₀ c₀ x v c t : ℝ} (h : Link j k x₀ v₀ c₀)
    (ha : Active x v c) (ht : Zone t) :
    bonus (x+t) ≤ (x+j.t)^3/27 + j.b*(t-j.t) +
      0.03*(t-j.t)^2 + 0.03*(x-x₀)^2 := by
  have := ha.xlo
  obtain ⟨hl,hh⟩ := ht
  obtain ⟨hl',hh'⟩ := h.zone
  unfold lo at hl hl'
  unfold hi at hh hh'
  rw [bonus_eq (show 0 ≤ x+t by linarith),h.slope]
  have h₁ := mixed (z := (x+x₀+2*j.t)/9) (b := 0.026)
    (by linarith [h.xlo]) (by linarith [h.xhi, ha.xhi]) (by norm_num) (x-x₀) (t-j.t)
  have h₂ : (3*x+2*j.t+t)/27 ≤ 0.017 := by linarith [ha.xhi]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (t-j.t)), sq_nonneg (x-x₀)]

private theorem fixed_psd (x v c : ℝ) :
    0 ≤ 0.26*x^2 + 0.042*v^2 + 0.23*c^2 + 0.316*x*c + 0.115*(x+c)*v := by
  linarith only [sq_nonneg (520*x+316*c+115*v),
    sq_nonneg (30455*v+23460*c), sq_nonneg c]

private theorem error_term {x v c : ℝ} {a b θ φ x₀ v₀ c₀ : ℝ}
    (hx : 0.30 ≤ x) (hx' : x ≤ 0.316) (hc : 0.34 ≤ c) (hc' : c ≤ 0.356)
    (hv : 0.21 ≤ v)
    (hx₀ : 0.305 ≤ x₀) (hx₀' : x₀ ≤ 0.31)
    (hv₀ : 0.228 ≤ v₀) (hv₀' : v₀ ≤ 0.232)
    (hc₀ : 0.345 ≤ c₀) (hc₀' : c₀ ≤ 0.35)
    (ha : a ≤ 0.041) (hb : 0 ≤ b) (hb' : b ≤ 0.002)
    (hθ : θ ≤ -0.2) (hφ : -0.245 ≤ φ) (hφ' : φ ≤ -0.2)
    (X V C : ℝ) :
    -c*X^2 - x*C^2 + (1-2*x₀-2*c₀)*X*C + (1-x-v-c)*V^2/4 -
      v₀/2*(X+C+V)*V + (x+2*x₀+3*θ)*X^2/27 + a*(c+2*c₀)*C^2 +
      b*(c+c₀)*C*(V-X-φ*C) + 0.03*c*(V-X-φ*C)^2 + 0.03*X^2 ≤ 0 := by
  have hxc := mixed (z := 1-2*x₀-2*c₀+0.316) (b := 0.016)
    (by linarith) (by linarith) (by norm_num) X C
  have hxv := mixed (z := 0.115-v₀/2) (b := 0.001)
    (by linarith) (by linarith) (by norm_num) X V
  have hcv := mixed (z := 0.115-v₀/2) (b := 0.001)
    (by linarith) (by linarith) (by norm_num) C V
  have hch := mixed (z := b*(c+c₀)) (b := 0.0015)
    (by nlinarith) (by nlinarith) (by norm_num) C (V-X-φ*C)
  have hhh : (V-X-φ*C)^2 ≤ 2.25*(X^2+V^2)+0.5625*C^2 := by
    have hφ₂ : φ^2 ≤ 0.0625 := by nlinarith
    linarith only [sq_nonneg (X+V),sq_nonneg (V-X+8*φ*C),
      mul_le_mul_of_nonneg_right hφ₂ (sq_nonneg C)]
  have he : 0.03*c ≤ 0.0107 := by linarith
  have hh : -c + (x+2*x₀+3*θ)/27 + 0.03 ≤ -0.297 := by linarith
  have hvv : (1-x-v-c)/4-v₀/2 ≤ -0.0765 := by linarith
  have hcc : -x + a*(c+2*c₀) ≤ -0.256 := by nlinarith
  linarith only [hxc,hxv,hcv,hch,hhh,fixed_psd X V C,
    mul_le_mul_of_nonneg_right he (sq_nonneg (V-X-φ*C)),
    mul_le_mul_of_nonneg_right hh (sq_nonneg X),
    mul_le_mul_of_nonneg_right hvv (sq_nonneg V),
    mul_le_mul_of_nonneg_right hcc (sq_nonneg C),
    sq_nonneg X,sq_nonneg V,sq_nonneg C]

private theorem tiny_mul {z x : ℝ} (hz : tiny z) (hl : -1 ≤ x) (hh : x ≤ 1) :
    z*x ≤ ρ := by
  obtain ⟨hl',hh'⟩ := hz
  have hp : 0 ≤ ρ := by unfold ρ; positivity
  rcases le_total x 0 with hx|hx <;> nlinarith

theorem Jet.expand (k : Jet) {x v c : ℝ} (h : Active x v c) :
    c^3*k.quad (angle x v c) =
    k.a*c^3 + k.b*c^2*(v-x-c*k.t) + 0.03*c*(v-x-c*k.t)^2 := by
  have he : v-x-c*k.t = c*(angle x v c - k.t) := by linarith only [h.eq]
  rw [he, Jet.quad]
  ring

set_option maxHeartbeats 3000000 in
theorem Link.majorize {j k : Jet} {x₀ v₀ c₀ x v c u t : ℝ} (h : Link j k x₀ v₀ c₀)
    (hf : Feasible x v c u) (ha : Active x v c) (ht : Zone t) :
    core x v c u + c^3*k.quad (angle x v c) + bonus (x+t) ≤ j.quad t + 4*ρ := by
  have hu : u = 1-x-v-c := by linarith [hf.total]
  subst u
  have hv : 0.21 ≤ v := by
    have hh := ha.next.1
    unfold lo at hh
    linarith only [ha.eq,ha.xlo,ha.chi,mul_le_mul_of_nonneg_left hh ha.cp.le]
  have hv' : v ≤ 1 := by linarith [hf.un,hf.xn,hf.cn]
  have hx := tiny_mul h.rx (x := x-x₀) (by linarith [h.xhi, ha.xlo])
    (by linarith [h.xlo, ha.xhi])
  have hvv := tiny_mul h.rv (x := v-v₀) (by linarith [h.vhi]) (by linarith [h.vlo])
  have hc := tiny_mul h.rc (x := c-c₀) (by linarith [h.chi, ha.clo])
    (by linarith [h.clo, ha.chi])
  have hcub := bonus_taylor h ha ht
  have hquad := error_term ha.xlo ha.xhi ha.clo ha.chi hv h.xlo h.xhi h.vlo h.vhi h.clo h.chi
    h.valHi h.slopeLo h.slopeHi h.zone.2 h.childZone.1 h.childZone.2
    (x-x₀) (v-v₀) (c-c₀)
  have he : v-x-c*k.t = (v-v₀)-(x-x₀)-k.t*(c-c₀) := by linarith only [h.next]
  have hc₀ := h.height.2
  rw [h.slope] at hx
  rw [Jet.expand _ ha, he]
  unfold Jet.quad
  unfold core at hc₀ ⊢
  linarith only [hx,hvv,hc,hcub,hquad,hc₀]

end Erdos837.Split
