import Erdos837.Split.Base

/-! # The single marked-mass envelope and its transfer bounds -/

noncomputable section
namespace Erdos837.Split

theorem edit_le_bonus {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (y : ℝ) :
    r*b*(y-r-b) ≤ bonus y := by
  by_cases h : 0 ≤ y-r-b
  · rw [bonus_eq (show 0 ≤ y by linarith)]
    have h₁ := mul_nonneg (sq_nonneg (r-b)) h
    have h₂ := mul_nonneg (sq_nonneg (y*2-3*(r+b))) (show 0 ≤ y+3*(r+b) by linarith)
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr hb) (le_of_not_ge h)).trans
      (by unfold bonus; positivity)

theorem line_le_bonus {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (d p z : ℝ) :
    line d p r b z ≤ p + bonus (d+z) :=
  add_le_add_right (edit_le_bonus hr hb (d+z)) _

theorem line_reached {d z : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hz : z ≤ 0)
    (hz' : 0 ≤ 1+z) (p : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ d ∧ 3*r ≤ 1+z ∧ line d p r r z = p + bonus (d+z) := by
  by_cases h : 0 ≤ d+z
  · refine ⟨(d+z)/3, by linarith, by linarith, by linarith, ?_⟩
    rw [line, bonus_eq h]
    ring
  · exact ⟨0, le_rfl, hd, by linarith, by simp [line, bonus_zero (le_of_not_ge h)]⟩

private theorem local_square {s z a k : ℝ} (hz : 0 ≤ z)
    (hk : 0 < k) (hm : z ≤ 324*k*(a-1/27))
    (hs : k ≤ 0.23-z/9-(0.21152+1/27)*s) :
    (s+z)^3/27 - s^2*(0.23-0.21152*s) ≤ a*z^3 := by
  apply le_of_mul_le_mul_left _ hk
  linarith only [sq_nonneg (18*k*s-z^2),
    mul_nonneg (pow_nonneg hz 3) (sub_nonneg.mpr hm),
    mul_nonneg (mul_nonneg hk.le (sq_nonneg s)) (sub_nonneg.mpr hs)]

private theorem short_cubic {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 0.6934)
    (hz : 0 ≤ z) (hz' : z ≤ 0.1266) :
    (s+z)^3/27 - s^2*(0.23-0.21152*s) ≤ 0.039*z^3 := by
  by_cases h : s ≤ 0.05
  · exact local_square hz (k := 0.2) (by norm_num) (by linarith) (by linarith)
  · have h₁ : z^2/9 ≤ 0.04*s := by nlinarith
    have h₂ : 0.04 ≤ 0.23-z/9-(0.21152+1/27)*s := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂
      (sq_nonneg s), pow_nonneg hz 3]

private theorem long_cubic {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 0.6934)
    (hz : 0 ≤ z) (hz' : z ≤ 0.3566) :
    (s+z)^3/27 - s^2*(0.23-0.21152*s) ≤ 0.062*z^3 := by
  by_cases h : s ≤ 0.58
  · exact local_square hz (k := 0.045) (by norm_num) (by linarith) (by linarith)
  · have h₁ : (s+z)^3/27 - 0.062*z^3 ≤ (s+0.3566)^3/27 - 0.062*0.3566^3 := by
      have ha : 0 ≤ s^2/9 + s*(z+0.3566)/9 -
          (0.062-1/27)*(z^2+0.3566*z+0.3566^2) := by nlinarith
      linarith only [mul_nonneg (sub_nonneg.mpr hz') ha]
    have h₂ : 0 ≤ (0.21152+1/27)*(s^2+0.6934*s+0.6934^2)
        - (0.23-0.3566/9)*(s+0.6934)+0.3566^2/9 := by nlinarith
    linarith only [h₁, mul_nonneg (sub_nonneg.mpr hs') h₂]

private theorem shifted_bound {d p t a : ℝ} (h : Bound d p) (hz : 0 ≤ q+t)
    (ha : 1/27 ≤ a)
    (hpoly : ∀ s : ℝ, 0 ≤ s → s ≤ 0.6934 →
      (s+(q+t))^3/27 - s^2*(0.23-0.21152*s) ≤ a*(q+t)^3) :
    p + bonus (d+t) ≤ W + a*(q+t)^3 := by
  rcases le_total d q with hd | hd
  · have hb := bonus_mono (add_le_add_left hd t)
    rw [bonus_eq hz] at hb
    linarith [h.raw, mul_le_mul_of_nonneg_right ha (pow_nonneg hz 3)]
  · have hc := h.marked hd
    have h' := hpoly (d-q) (sub_nonneg.mpr hd) (by unfold q; linarith [h.le])
    rw [bonus_eq (show 0 ≤ d+t by linarith)]
    unfold cap at hc
    linarith only [hc,h']

theorem short_bound {d p t : ℝ} (h : Bound d p) (hl : 0 ≤ q+t) (hr : t ≤ -0.18) :
    p + bonus (d+t) ≤ W + 0.039*(q+t)^3 :=
  shifted_bound h hl (by norm_num) fun _ hs h' =>
    short_cubic hs h' hl (by unfold q; linarith)

theorem long_bound {d p t : ℝ} (h : Bound d p) (hl : 0 ≤ q+t) (hr : t ≤ 0.05) :
    p + bonus (d+t) ≤ W + 0.062*(q+t)^3 :=
  shifted_bound h hl (by norm_num) fun _ hs h' =>
    long_cubic hs h' hl (by unfold q; linarith)

theorem left_bound {d p t : ℝ} (h : Bound d p) (hl : q+t ≤ 0) :
    p + bonus (d+t) ≤ W := by
  have hh := short_bound h (t := -q) (by linarith) (by norm_num [q])
  simpa using (add_le_add_right (bonus_mono (show d+t ≤ d+-q by linarith)) p).trans hh

theorem right_bound {d p t : ℝ} (h : Bound d p) (hl : 0.05 ≤ t) :
    p + bonus (d+t) ≤ 0.000008 + (1+t)^3/27 := by
  have hh := long_bound h (t := 0.05) (by norm_num [q]) le_rfl
  have he := bonus_diff h.le hl
  rw [bonus_eq (show 0 ≤ 1+t by linarith), bonus_eq (show (0:ℝ) ≤ 1+0.05 by norm_num)] at he
  unfold W q at hh
  linarith

theorem far_bound {d p r b t : ℝ} (h : Bound d p) (hr : 0 ≤ r) (hr' : r ≤ d)
    (ht : 2 ≤ t) : line d p r b t ≤ W + t^2/4 := by
  have h₁ := mul_nonneg hr (sq_nonneg (2*b-(d+t-r)))
  have hrd : r*d ≤ 1 := by nlinarith [h.le]
  have h₂ := mul_nonneg (sub_nonneg.mpr hr')
    (show 0 ≤ t^2-r*(2*t+d-r) by nlinarith [h.le, sq_nonneg (t-r-1)])
  unfold line
  linarith only [h.raw,h₁,h₂,mul_le_mul_of_nonneg_right h.le (sq_nonneg t)]

structure LineData (d p r b : ℝ) : Prop where
  bound : Bound d p
  rn : 0 ≤ r
  rd : r ≤ d
  bn : 0 ≤ b

/-- Homogeneous upper bounds on the five cones. All are valid on the
shared faces, including the zero-child case. -/
structure Caps (x v c y : ℝ) : Prop where
  left : q*c+v-x ≤ 0 → y ≤ W*c^3
  short : 0 ≤ q*c+v-x → v-x ≤ -0.18*c →
    y ≤ W*c^3 + 0.039*(q*c+v-x)^3
  mid : -0.18*c ≤ v-x → v-x ≤ 0.05*c →
    y ≤ W*c^3 + 0.062*(q*c+v-x)^3
  right : 0.05*c ≤ v-x → v-x ≤ 2*c →
    y ≤ 0.000008*c^3 + (c+v-x)^3/27
  far : 2*c ≤ v-x → y ≤ W*c^3 + c*(v-x)^2/4

theorem gain_caps {d p r b x v c : ℝ} (h : LineData d p r b) (hc : 0 ≤ c) :
    Caps x v c (gain d p r b x v c) := by
  rcases hc.eq_or_lt with he|hc
  · subst c
    constructor <;> intro ha <;> try intro hb
    all_goals norm_num [gain] at * <;> positivity
  rw [gain_eq hc]
  let t := angle x v c
  have he : c*t = v-x := by unfold t angle; field_simp
  have hs : ∀ a : ℝ, a ≤ t ↔ a*c ≤ v-x := fun a => (le_div_iff₀ hc)
  have ht : ∀ a : ℝ, t ≤ a ↔ v-x ≤ a*c := fun a => (div_le_iff₀ hc)
  have hl := line_le_bonus h.rn h.bn d p t
  have hn := pow_nonneg hc.le 3
  have eq (a : ℝ) : c^3*(a+t)^3 = (a*c+v-x)^3 := by
    rw [← mul_pow, mul_add, he]; ring
  constructor
  · intro ha
    have hu := (ht (-q)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (hl.trans (left_bound h.bound (by linarith))) hn).trans_eq
      (mul_comm _ _)
  · intro ha hb
    have hu := (hs (-q)).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left
      (hl.trans (short_bound h.bound (by linarith) ((ht _).mpr hb))) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, eq q]
  · intro ha hb
    have hu := (hs _).mpr ha
    have hh := mul_le_mul_of_nonneg_left
      (hl.trans (long_bound h.bound (by unfold q; linarith) ((ht _).mpr hb))) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, eq q]
  · intro ha _
    have hh := mul_le_mul_of_nonneg_left
      (hl.trans (right_bound h.bound ((hs _).mpr ha))) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, eq 1]
  · intro ha
    have hh := mul_le_mul_of_nonneg_left (far_bound (b := b) h.bound h.rn h.rd ((hs _).mpr ha)) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, congrArg (fun z : ℝ => c*z^2) he]

theorem square_bound {d p : ℝ} (h : Bound d p) : p + (d+0.1)^2/40 ≤ 0.048 := by
  rcases le_total d q with hd | hd
  · have hh := h.raw
    unfold q at hd
    unfold W at hh
    nlinarith [h.nonneg]
  · have hh := h.marked hd
    unfold cap W q at hh
    have hk : 0.083 ≤ 0.23-0.21152*(d-0.3066) := by linarith [h.le]
    linarith only [hh,mul_le_mul_of_nonneg_left hk (sq_nonneg (d-0.3066)),
      sq_nonneg (0.058*d-(0.083*0.3066+0.0025))]

theorem large_child {d p r b x v c K : ℝ} (h : LineData d p r b) (hx : 0 ≤ x)
    (hc : 0.95 ≤ c) (hc' : c ≤ 1) (hb : c*b ≤ v) (hv : v ≤ 1-c)
    (hk : K ≤ (1-c)^2/2) : K + gain d p r b x v c ≤ W := by
  have cp : 0 < c := by linarith
  have b1 : b ≤ 0.1 := by nlinarith [h.bn]
  have z1 : angle x v c ≤ 0.1 := (div_le_iff₀ cp).mpr (by linarith)
  have h₁ : r*(d+angle x v c-r-b) ≤ (d+0.1)^2/4 := by
    nlinarith [h.rn, h.bn, sq_nonneg (2*r-d-0.1)]
  have hl : line d p r b (angle x v c) ≤ W+0.08*b := by
    have hh := h.bound.raw
    unfold W at hh
    unfold line W
    linarith only [h.bn, mul_le_mul_of_nonneg_left h₁ h.bn,
      mul_le_mul_of_nonneg_left (square_bound h.bound) h.bn,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-10*b by linarith)]
  rw [gain_eq cp]
  have h₂ : c*b ≤ 1-c := hb.trans hv
  have hc₁ : 0 ≤ 1-c := by linarith
  have h₃ : (1-c)/2 + 0.08*c^2 ≤ W*(1+c+c^2) := by
    unfold W
    nlinarith [mul_nonneg (show 0 ≤ c by linarith) hc₁]
  linarith only [hk, mul_le_mul_of_nonneg_left hl (pow_nonneg cp.le 3),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg c), mul_le_mul_of_nonneg_left h₃ hc₁]

/-- At the artificial cut the unrestricted split parameter already loses. -/
theorem at_cut {d p r b x v c K : ℝ} (h : LineData d p r b) (hx : 0 ≤ x)
    (hc : c = 0.95) (hv : v ≤ 1-c) (hk : K ≤ (1-c)^2/2) :
    K + gain d p r b x v c ≤ W := by
  have cp : 0 < c := by linarith
  have ht : angle x v c ≤ 0.053 := (div_le_iff₀ cp).mpr (by linarith)
  have hl := (line_le_bonus h.rn h.bn d p _).trans <|
    (add_le_add_right (bonus_mono (add_le_add_right ht d)) p).trans <|
    right_bound h.bound (by norm_num)
  rw [gain_eq cp]
  have hh := mul_le_mul_of_nonneg_left hl (pow_nonneg cp.le 3)
  unfold W
  subst c
  linarith

end Erdos837.Split
