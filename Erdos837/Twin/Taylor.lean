import Erdos837.Twin.Chain
import Erdos837.Twin.Certificates.Tangent

/-!
# Taylor bounds shared by the five-cycle step and selector

All Taylor remainders are expanded exactly. At a cubic monomial the
coefficient of each quadratic term is the average with weights 2:1 on
the center and the test point. Absolute deviations of those coefficients
therefore cost just one small diagonal correction per incident edge.
-/

noncomputable section
namespace Erdos837.Twin
open Split (angle bonus bonus_eq)

structure Jet where
  t : ℝ
  a : ℝ
  b : ℝ

def Jet.quad (k : Jet) (t : ℝ) := k.a + k.b*(t-k.t) + 0.02*(t-k.t)^2

def ρ : ℝ := 1/10^36

def tiny (z : ℝ) := -ρ ≤ z ∧ z ≤ ρ

theorem tiny.mul {z t : ℝ} (h : tiny z) (ht : -1 ≤ t) (ht' : t ≤ 1) : z*t ≤ ρ := by
  have hn : 0 ≤ ρ := by unfold ρ; positivity
  rcases le_total t 0 with h₀|h₀
  · linarith only [mul_le_mul_of_nonpos_right h.1 h₀, mul_le_mul_of_nonneg_left ht hn]
  · linarith only [mul_le_mul_of_nonneg_right h.2 h₀, mul_le_mul_of_nonneg_left ht' hn]

private theorem mixed {z b : ℝ} (hz : -b ≤ z) (hz' : z ≤ b) (hb : 0 ≤ b) (x y : ℝ) :
    z*x*y ≤ b/2*(x^2+y^2) := by
  rcases le_total (x*y) 0 with h|h
  · linarith only [mul_le_mul_of_nonpos_right hz h, mul_nonneg hb (sq_nonneg (x+y))]
  · linarith only [mul_le_mul_of_nonneg_right hz' h, mul_nonneg hb (sq_nonneg (x-y))]

def Near (ε a u x : ℝ) := |(2*u+x)/3-a| ≤ ε

theorem triple {ε a b c u v w x y z : ℝ} (he : 0 ≤ ε)
    (hx : Near ε a u x) (hy : Near ε b v y) (hz : Near ε c w z) :
    x*y*z ≤ u*v*w + v*w*(x-u) + u*w*(y-v) + u*v*(z-w) +
      c*(x-u)*(y-v) + a*(y-v)*(z-w) + b*(x-u)*(z-w) +
      ε*((x-u)^2+(y-v)^2+(z-w)^2) := by
  linarith only [mixed (abs_le.mp hx).1 (abs_le.mp hx).2 he (y-v) (z-w),
    mixed (abs_le.mp hy).1 (abs_le.mp hy).2 he (x-u) (z-w),
    mixed (abs_le.mp hz).1 (abs_le.mp hz).2 he (x-u) (y-v)]

structure Admissible (k : Jet) : Prop where
  zone : Zone k.t
  a₀ : 0 ≤ k.a
  a₁ : k.a ≤ 0.041
  b₀ : 0 ≤ k.b
  b₁ : k.b ≤ 0.002

private theorem increment {k : Jet} {c c₀ : ℝ} (hk : Admissible k)
    (hc : 0 ≤ c) (hc' : c ≤ 0.255) (h₀ : 0 ≤ c₀) (h₀' : c₀ ≤ 0.25)
    (X V C : ℝ) :
    k.a*(2*c₀+c)*C^2 + k.b*(c+c₀)*C*(V-X-k.t*C) + 0.02*c*(V-X-k.t*C)^2 ≤
      0.034*C^2 + 0.0065*(V-X)^2 := by
  have ha : k.a*(2*c₀+c) ≤ 0.031 := by nlinarith [hk.a₁]
  have hb : k.b*(c+c₀) ≤ 0.00102 := by nlinarith [hk.b₁]
  have hn : 0 ≤ k.b*(c+c₀) := mul_nonneg hk.b₀ (by linarith)
  have he := mixed (by linarith : -0.00102 ≤ k.b*(c+c₀)) hb (by norm_num) C (V-X-k.t*C)
  have ht : k.t^2 ≤ 0.168^2 := by nlinarith [hk.zone.1,hk.zone.2]
  linarith only [he, mul_le_mul_of_nonneg_right ha (sq_nonneg C),
    mul_le_mul_of_nonneg_right hc' (sq_nonneg (V-X-k.t*C)),
    mul_le_mul_of_nonneg_right ht (sq_nonneg C), sq_nonneg (V-X+10*k.t*C),
    sq_nonneg C, sq_nonneg (V-X)]

theorem jet_taylor {k : Jet} {x₀ v₀ c₀ x v c : ℝ} (hk : Admissible k)
    (hc : 0 < c) (hc' : c ≤ 0.255) (h₀ : 0 ≤ c₀) (h₀' : c₀ ≤ 0.25)
    (ht : v₀-x₀ = c₀*k.t) :
    c^3*k.quad (angle x v c) ≤ c₀^3*k.a +
      c₀^2*((3*k.a-k.t*k.b)*(c-c₀) + k.b*((v-v₀)-(x-x₀))) +
      0.034*(c-c₀)^2 + 0.0065*((v-v₀)-(x-x₀))^2 := by
  have he : c^3*k.quad (angle x v c) =
      c^3*k.a+c^2*k.b*(v-x-c*k.t)+0.02*c*(v-x-c*k.t)^2 := by
    unfold Jet.quad angle
    field_simp
  rw [he,show v₀ = x₀+c₀*k.t by linarith]
  linarith only [increment hk hc.le hc' h₀ h₀' (x-x₀) (v-(x₀+c₀*k.t)) (c-c₀)]

theorem bonus_taylor {j : Jet} {d d₀ t : ℝ} (h : Zone t) (hj : j.t ≤ -0.14)
    (hd : |d-0.21| ≤ 0.014) (hd₀ : |d₀-0.21| ≤ 0.002) (hb : j.b = (d₀+j.t)^2/9) :
    bonus (d+t) ≤ (d₀+j.t)^3/27 + j.b*(d-d₀) + j.b*(t-j.t) +
      0.02*(d-d₀)^2 + 0.02*(t-j.t)^2 := by
  have he : 2*(d₀+j.t)+d+t ≤ 0.27 := by linarith [(abs_le.mp hd₀).2,(abs_le.mp hd).2,h.2]
  rw [bonus_eq (show 0 ≤ d+t by linarith [(abs_le.mp hd).1,h.1]),hb]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ((d-d₀)+(t-j.t))),
    sq_nonneg ((d-d₀)-(t-j.t))]

def marginal (k : Jet) (d z x v c : ℝ) :=
  d*(z+x)+x*v+c^2*(3*k.a-k.t*k.b)

/-- The residuals are checked on rational centers, not on algebraic roots. -/
structure Link (j k : Jet) (d z x v c : ℝ) : Prop where
  hd : |d-0.21| ≤ 0.002
  hz : |z-0.173| ≤ 0.002
  hx : |x-0.205| ≤ 0.002
  hv : |v-0.171| ≤ 0.002
  hc : |c-0.241| ≤ 0.002
  total : d+z+x+v+c=1
  zone : Zone j.t
  arg : j.t ≤ -0.14
  child : Admissible k
  next : v-x = c*k.t
  slope : j.b = (d+j.t)^2/9
  height : tiny (core d z x v c+c^3*k.a+(d+j.t)^3/27-j.a)
  gd : tiny (z*(v+c)+x*c+j.b-marginal k d z x v c)
  gz : tiny (d*(v+c)+x*v-marginal k d z x v c)
  gx : tiny (d*c+v*(z+c)-c^2*k.b-marginal k d z x v c)
  gv : tiny (d*z+x*(z+c)+c^2*k.b-marginal k d z x v c)

variable {j k : Jet} {d₀ z₀ x₀ v₀ c₀ d z x v c t : ℝ}

theorem Link.active (h : Link j k d z x v c) :
    Feasible d z x v c ∧ Active d z x v c ∧ angle x v c = k.t := by
  have hc : 0 < c := by linarith [(abs_le.mp h.hc).1]
  have he : angle x v c = k.t := (div_eq_iff hc.ne').mpr (h.next.trans (mul_comm _ _))
  refine ⟨⟨by linarith [(abs_le.mp h.hd).1], by linarith [(abs_le.mp h.hz).1],
    by linarith [(abs_le.mp h.hx).1], by linarith [(abs_le.mp h.hv).1], hc.le,h.total⟩,
    ⟨by linarith [h.hd], by linarith [h.hz], by linarith [h.hx], by linarith [h.hv],
      by linarith [h.hc], he.symm ▸ h.child.zone⟩,he⟩

private theorem close {x y a : ℝ} (hx : |x-a| ≤ 0.014) (hy : |y-a| ≤ 0.002) :
    Near 0.006 a y x := by
  obtain ⟨_,_⟩ := abs_le.mp hx
  obtain ⟨_,_⟩ := abs_le.mp hy
  rw [Near,abs_le]
  constructor <;> linarith

private theorem core_taylor (h : Link j k d₀ z₀ x₀ v₀ c₀) (hf : Feasible d z x v c)
    (ha : Active d z x v c) :
    core d z x v c + 0.034*(c-c₀)^2 + 0.0065*((v-v₀)-(x-x₀))^2 + 0.02*(d-d₀)^2 ≤
      core d₀ z₀ x₀ v₀ c₀ +
      (z₀*(v₀+c₀)+x₀*c₀)*(d-d₀) + (d₀*(v₀+c₀)+x₀*v₀)*(z-z₀) +
      (d₀*c₀+v₀*(z₀+c₀))*(x-x₀) + (d₀*z₀+x₀*(z₀+c₀))*(v-v₀) +
      (d₀*(z₀+x₀)+x₀*v₀)*(c-c₀) := by
  have hd := close ha.dbox h.hd
  have hz := close ha.zbox h.hz
  have hx := close ha.xbox h.hx
  have hv := close ha.vbox h.hv
  have hc := close ha.cbox h.hc
  have hn : (0:ℝ) ≤ 0.006 := by norm_num
  have hq := Certificate.step_psd (d-d₀) (z-z₀) (x-x₀) (v-v₀) (c-c₀)
    (by linarith [h.total, hf.total])
  unfold core
  linarith only [hq, triple hn hd hz hv, triple hn hd hz hc, triple hn hd hx hc,
    triple hn hx hv hz, triple hn hx hv hc]

private theorem residual {a b : ℝ} (ha : |a-b| ≤ 0.014) {a₀ : ℝ} (hb : |a₀-b| ≤ 0.002)
    {r : ℝ} (h : tiny r) : r*(a-a₀) ≤ ρ := by
  obtain ⟨_,_⟩ := abs_le.mp ha
  obtain ⟨_,_⟩ := abs_le.mp hb
  exact h.mul (by linarith) (by linarith)

theorem Link.majorize (h : Link j k d₀ z₀ x₀ v₀ c₀) (hf : Feasible d z x v c)
    (ha : Active d z x v c) (ht : Zone t) :
    core d z x v c + c^3*k.quad (angle x v c) + bonus (d+t) ≤ j.quad t + 5*ρ := by
  have hq := core_taylor h hf ha
  have he := jet_taylor (x := x) (v := v) h.child ha.pos ha.high (by linarith [(abs_le.mp h.hc).1] : 0 ≤ c₀)
    (by linarith [(abs_le.mp h.hc).2]) h.next
  have hb := bonus_taylor ht h.arg ha.dbox h.hd h.slope
  have hd := residual ha.dbox h.hd h.gd
  have hz := residual ha.zbox h.hz h.gz
  have hx := residual ha.xbox h.hx h.gx
  have hv := residual ha.vbox h.hv h.gv
  have hl := congrArg (fun y : ℝ => marginal k d₀ z₀ x₀ v₀ c₀ * y)
    (hf.total.trans h.total.symm)
  unfold marginal at hd hz hx hv hl
  unfold Jet.quad at he ⊢
  linarith only [hq,he,hb,h.height.2,hd,hz,hx,hv,hl]

end Erdos837.Twin
