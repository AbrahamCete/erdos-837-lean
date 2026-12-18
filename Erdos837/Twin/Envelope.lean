import Erdos837.Twin.Base

/-! # Conditional upper bounds on the five angular cones -/

noncomputable section
namespace Erdos837.Twin
open Split (bonus bonus_mono bonus_eq bonus_diff line gain angle gain_eq line_le_bonus)

variable {s z d p t : ℝ}

private theorem square {a k b : ℝ} (hz : 0 ≤ z)
    (hk : 0 < k) (hm : z ≤ 324*k*(a-1/27)) (hs : k ≤ b-z/9-s/27) :
    (s+z)^3/27 - b*s^2 ≤ a*z^3 := by
  apply le_of_mul_le_mul_left _ hk
  linarith only [sq_nonneg (18*k*s-z^2),
    mul_nonneg (pow_nonneg hz 3) (sub_nonneg.mpr hm),
    mul_nonneg (mul_nonneg hk.le (sq_nonneg s)) (sub_nonneg.mpr hs)]

private theorem short_cubic (hs : 0 ≤ s) (hs' : s ≤ 0.76)
    (hz : 0 ≤ z) (hz' : z ≤ 0.14) :
    (s+z)^3/27 - 0.05*s^2 ≤ 0.055*z^3 := by
  rcases le_total s 0.2 with h|h
  · exact square hz (k := 0.026) (by norm_num) (by linarith) (by linarith)
  have he : z^2/9 ≤ (0.05-z/9-s/27)*s := by
    rcases le_total s 0.5 with h₁|h₁
    · nlinarith [mul_nonneg (show 0 ≤ 0.05-z/9-s/27-0.015 by linarith) hs]
    · nlinarith [mul_nonneg (show 0 ≤ 0.05-z/9-s/27-0.005 by linarith) hs]
  linarith only [mul_le_mul_of_nonneg_right he hs, pow_nonneg hz 3]

private theorem tight_cubic (hs : 0 ≤ s) (hs' : s ≤ 0.793)
    (hz : 0 ≤ z) (hz' : z ≤ 0.107) :
    (s+z)^3/27 - 0.06*s^2 ≤ 0.049*z^3 := by
  rcases le_total s 0.25 with h|h
  · exact square hz (k := 0.033) (by norm_num) (by linarith) (by linarith)
  have he : z^2/9 ≤ (0.06-z/9-s/27)*s := by
    nlinarith [mul_nonneg (show 0 ≤ 0.06-z/9-s/27-0.01 by linarith) hs]
  linarith only [mul_le_mul_of_nonneg_right he hs, pow_nonneg hz 3]

private theorem long_cubic (hs : 0 ≤ s) (hs' : s ≤ 0.2) (hz : 0 ≤ z) :
    (s+z)^3/27 - 0.05*s^2 ≤ 0.103*z^3 := by
  linarith only [mul_nonneg (sq_nonneg (3*s-2*z))
    (show 0 ≤ 7/12*s+4/9*z by positivity),
    mul_le_mul_of_nonneg_left hs' (sq_nonneg s), pow_nonneg hz 3, sq_nonneg s]

private theorem end_cubic (hz : 0 ≤ z) (hz' : z ≤ 0.29) :
    0.042885 + (0.2+z)^3/27 - (0.2+0.29)^3/27 ≤ W + 0.103*z^3 := by
  have he : 0 ≤ (0.2^2*3+0.2*3*(z+0.29))/27 -
      (0.103-1/27)*(z^2+0.29*z+0.29^2) := by nlinarith
  unfold W
  linarith only [mul_nonneg (sub_nonneg.mpr hz') he]

theorem short_bound (h : Bound d p) (hz : 0 ≤ 0.24+t) (ht : t ≤ -0.1) :
    p + bonus (d+t) ≤ W + 0.055*(0.24+t)^3 := by
  rcases le_total d 0.24 with hd|hd
  · have hh := bonus_mono (add_le_add_left hd t)
    rw [bonus_eq hz] at hh
    linarith [h.raw,pow_nonneg hz 3]
  rw [bonus_eq (show 0 ≤ d+t by linarith)]
  linarith only [h.marked hd, short_cubic (sub_nonneg.mpr hd)
    (by linarith [h.le]) hz (by linarith)]

theorem tight_bound (h : Bound d p) (hm : Tight d p) (hz : 0 ≤ 0.207+t) (ht : t ≤ -0.1) :
    p + bonus (d+t) ≤ W + 0.049*(0.207+t)^3 := by
  rcases le_total d 0.207 with hd|hd
  · have hh := bonus_mono (add_le_add_left hd t)
    rw [bonus_eq hz] at hh
    linarith [h.raw,pow_nonneg hz 3]
  rw [bonus_eq (show 0 ≤ d+t by linarith)]
  linarith only [hm hd, tight_cubic (sub_nonneg.mpr hd)
    (by linarith [h.le]) hz (by linarith)]

theorem long_bound (h : Bound d p) (hl : -0.1 ≤ t) (hr : t ≤ 0.05) :
    p + bonus (d+t) ≤ W + 0.103*(0.24+t)^3 := by
  have hz : 0 ≤ 0.24+t := by linarith
  rcases le_total d 0.24 with hd|hd
  · have hh := bonus_mono (add_le_add_left hd t)
    rw [bonus_eq hz] at hh
    linarith [h.raw,pow_nonneg hz 3]
  rcases le_total d 0.44 with hs|hs
  · rw [bonus_eq (show 0 ≤ d+t by linarith)]
    linarith only [h.marked hd,long_cubic (sub_nonneg.mpr hd) (by linarith) hz]
  · have he := bonus_diff hs hr
    rw [bonus_eq (by linarith : 0 ≤ 0.44+t),
      bonus_eq (by linarith : 0 ≤ d+0.05),bonus_eq (by norm_num : (0:ℝ) ≤ 0.44+0.05)] at he
    linarith only [he,h.endpoint,end_cubic hz (by linarith)]

theorem right_bound (h : Bound d p) (ht : 0.05 ≤ t) :
    p + bonus (d+t) ≤ 0.00001 + (1+t)^3/27 := by
  have he := bonus_diff h.le ht
  rw [bonus_eq (by linarith [h.nonneg] : 0 ≤ d+0.05),
    bonus_eq (by norm_num : (0:ℝ) ≤ 1+0.05),bonus_eq (by linarith : 0 ≤ 1+t)] at he
  linarith only [he,h.endpoint]

structure LineData (d p r b : ℝ) : Prop where
  bound : Bound d p
  rn : 0 ≤ r
  rd : r ≤ d
  bn : 0 ≤ b

variable {r b x v c : ℝ}

theorem far_bound (h : LineData d p r b) (ht : 2 ≤ t) : line d p r b t ≤ W + t^2/4 := by
  have h₁ := mul_nonneg h.rn (sq_nonneg (2*b-(d+t-r)))
  have h₂ := mul_nonneg (sub_nonneg.mpr h.rd)
    (show 0 ≤ t^2-r*(2*t+d-r) by nlinarith [h.bound.le,h.rd,h.rn,sq_nonneg (t-r-1)])
  unfold line
  linarith only [h.bound.raw,h₁,h₂,mul_le_mul_of_nonneg_right h.bound.le (sq_nonneg t)]

/-- The two short cones are refined at positive depth, while the
remaining bounds are shared between the step and the selector. -/
structure Caps (q k x v c y : ℝ) : Prop where
  left : q*c+v-x ≤ 0 → y ≤ W*c^3
  short : 0 ≤ q*c+v-x → v-x ≤ -0.1*c →
    y ≤ W*c^3 + k*(q*c+v-x)^3
  mid : -0.1*c ≤ v-x → v-x ≤ 0.05*c →
    y ≤ W*c^3 + 0.103*(0.24*c+v-x)^3
  right : 0.05*c ≤ v-x → v-x ≤ 2*c →
    y ≤ 0.00001*c^3 + (c+v-x)^3/27
  far : 2*c ≤ v-x → y ≤ W*c^3 + c*(v-x)^2/4

private theorem gain_caps_aux {q k : ℝ} (h : LineData d p r b) (hc : 0 ≤ c)
    (hq : 0.1 ≤ q) (hk : 0 ≤ k)
    (hshort : ∀ {t}, 0 ≤ q+t → t ≤ -0.1 → p + bonus (d+t) ≤ W + k*(q+t)^3) :
    Caps q k x v c (gain d p r b x v c) := by
  rcases hc.eq_or_lt with he|hc
  · subst c
    constructor <;> intro ha <;> try intro hb
    all_goals norm_num [gain] at * <;> positivity
  rw [gain_eq hc]
  let t := angle x v c
  have he : c*t = v-x := by unfold t angle; field_simp
  have hs : ∀ a : ℝ, a ≤ t ↔ a*c ≤ v-x := fun a => le_div_iff₀ hc
  have ht : ∀ a : ℝ, t ≤ a ↔ v-x ≤ a*c := fun a => div_le_iff₀ hc
  have hl := line_le_bonus h.rn h.bn d p t
  have hn := pow_nonneg hc.le 3
  have eq (a : ℝ) : c^3*(a+t)^3 = (a*c+v-x)^3 := by
    rw [← mul_pow, mul_add, he]; ring
  constructor
  · intro ha
    have hu := (ht (-q)).mpr (by linarith)
    have hh := hshort (t := -q) (by linarith) (by linarith)
    have hh' : p + bonus (d+t) ≤ W := by
      simpa using (add_le_add_right (bonus_mono (add_le_add_right hu d)) p).trans hh
    exact (mul_le_mul_of_nonneg_left (hl.trans hh') hn).trans_eq (mul_comm _ _)
  · intro ha hb
    have hu := (hs (-q)).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left
      (hl.trans (hshort (by linarith) ((ht _).mpr hb))) hn
    change c^3 * line d p r b t ≤ _
    rw [mul_add,mul_left_comm _ k,eq] at hh
    simpa [mul_comm] using hh
  · intro ha hb
    have hh := mul_le_mul_of_nonneg_left
      (hl.trans (long_bound h.bound ((hs _).mpr ha) ((ht _).mpr hb))) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, eq 0.24]
  · intro ha _
    have hh := mul_le_mul_of_nonneg_left
      (hl.trans (right_bound h.bound ((hs _).mpr ha))) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, eq 1]
  · intro ha
    have hh := mul_le_mul_of_nonneg_left (far_bound h ((hs _).mpr ha)) hn
    change c^3 * line d p r b t ≤ _
    linarith only [hh, congrArg (fun z : ℝ => c*z^2) he]

theorem gain_caps (h : LineData d p r b) (hc : 0 ≤ c) :
    Caps 0.24 0.055 x v c (gain d p r b x v c) :=
  gain_caps_aux h hc (by norm_num) (by norm_num) (short_bound h.bound)

theorem tight_caps (h : LineData d p r b) (hm : Tight d p) (hc : 0 ≤ c) :
    Caps 0.207 0.049 x v c (gain d p r b x v c) :=
  gain_caps_aux h hc (by norm_num) (by norm_num) (tight_bound h.bound hm)

theorem square_bound (h : Bound d p) : p + (d+0.1)^2/40 ≤ 0.048 := by
  rcases le_total d 0.24 with hd|hd
  · have hh := h.raw
    unfold W at hh
    nlinarith [h.nonneg]
  · have hh := h.marked hd
    unfold W at hh
    nlinarith [sq_nonneg (d-0.58)]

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


end Erdos837.Twin
