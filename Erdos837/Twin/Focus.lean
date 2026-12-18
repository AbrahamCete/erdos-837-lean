import Erdos837.Twin.Selector
import Erdos837.Twin.Precision
import Erdos837.Twin.Certificates.Focus

/-! # The uniform cap bound and a second localization for the plain selector -/

noncomputable section
namespace Erdos837.Twin
open Certificate
open Split (Family bonus angle)

variable {G : Family} {n : ℕ} {u b z x v c a d p y : ℝ}

theorem rough_jet {t : ℝ} (ht : Zone t) :
    j00.quad t + 1/10^30 ≤
      0.040428222 + 0.000324*(t+0.15478) + 0.02001*(t+0.15478)^2 := by
  dsimp [Jet.quad,j00,d00]
  linarith only [sq_nonneg (t+0.15478),ht.1,ht.2]

theorem rough_gain (ht : Transmits u x v c) :
    c^3*(j00.quad (angle x v c) + 1/10^30) ≤
      0.040428222*c^3+0.000324*c^2*(v-x+0.15478*c)+0.02001*c*(v-x+0.15478*c)^2 := by
  apply (mul_le_mul_of_nonneg_left (rough_jet ht.next) (pow_nonneg ht.pos.le 3)).trans_eq
  have := ht.pos
  unfold angle
  field_simp

theorem capped_upper (h : Terminal G) (ha : A₀ ≤ a) (ha' : a ≤ A₁)
    (hy : y ∈ Scores (chain G (n+18)) a) : y ≤ F₁ := by
  obtain ⟨u,b,z,x,v,c,d,p,hp,hf,ht,hu⟩ := top_active h (n+17) (.capped ha ha') hy
  have hj := (sharp_profile h n).upper hp ht.next
  have hb := (mul_le_mul_of_nonneg_left hj (pow_nonneg hf.cn 3)).trans (rough_gain ht)
  have he := outer_capped hf ht.low ht.high ht.ub ((le_div_iff₀ ht.pos).mp ht.next.1)
    ((div_le_iff₀ ht.pos).mp ht.next.2)
  unfold outer at hu
  unfold A₁ at ha'
  unfold F₁
  linarith only [hu,hb,he,mul_le_mul_of_nonneg_right ha' (pow_nonneg hf.un 3)]

structure Close (u b z x v c : ℝ) : Prop where
  hu : |u-0.026841| ≤ 0.00082
  hb : |b-0.232290| ≤ 0.00082
  hz : |z-0.170270| ≤ 0.00082
  hx : |x-0.181460| ≤ 0.00082
  hv : |v-0.143429| ≤ 0.00082
  hc : |c-0.245710| ≤ 0.00082

theorem focus (hf : Outer u b z x v c) (ht : Transmits u x v c)
    (hy : A₀ ≤ outer u b z x v c + c^3*(j00.quad (angle x v c) + 1/10^30)) :
    Close u b z x v c := by
  have he := outer_focus hf ht.low ht.high ht.ub ((le_div_iff₀ ht.pos).mp ht.next.1)
    ((div_le_iff₀ ht.pos).mp ht.next.2)
  unfold A₀ outer at hy
  have hl : (u-0.026841)^2+(b-0.232290)^2+(z-0.170270)^2+(x-0.181460)^2+
      (v-0.143429)^2+(c-0.245710)^2 ≤ 1/1500000 := by
    linarith only [he,hy,rough_gain ht]
  have close (a : ℝ) (ha : a^2 ≤ 1/1500000) : |a| ≤ 0.00082 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hu := sq_nonneg (u-0.026841)
  have hb := sq_nonneg (b-0.232290)
  have hz := sq_nonneg (z-0.170270)
  have hx := sq_nonneg (x-0.181460)
  have hv := sq_nonneg (v-0.143429)
  have hc := sq_nonneg (c-0.245710)
  constructor <;> apply close <;> linarith only [hl,hu,hb,hz,hx,hv,hc]

end Erdos837.Twin
