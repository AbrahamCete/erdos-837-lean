import Erdos837.Split.Envelope
import Erdos837.Split.Certificates.Cone0
import Erdos837.Split.Certificates.Cone1
import Erdos837.Split.Certificates.Cone2
import Erdos837.Split.Certificates.Cone3
import Erdos837.Split.Certificates.Cone4
import Erdos837.Split.Certificates.Cone5

/-! # Global step optimization and localization

The two endpoints suffice because the comparison trial keeps its mark
fixed. The middle cone also certifies a quadratic loss away from the
transmitting region. No assumption on the support of a child is made.
-/

noncomputable section
namespace Erdos837.Split
open Certificate

structure StepResult (x v c y : ℝ) : Prop where
  bound : Bound x y
  first : ∀ t, Zone t → y + bonus (x+t) < trial₀ t
  transmit : ∀ t, Zone t → trial₁ t ≤ y + bonus (x+t) → Active x v c

theorem StepResult.weaken {x v c y w : ℝ} (h : StepResult x v c y) (hw : w ≤ y) :
    StepResult x v c w where
  bound := ⟨h.bound.nonneg, h.bound.le, hw.trans h.bound.raw, fun hq => hw.trans (h.bound.marked hq)⟩
  first t ht := (add_le_add_left hw _).trans_lt (h.first t ht)
  transmit t ht hs := h.transmit t ht (hs.trans (add_le_add_left hw _))

private theorem compare_cube {x d a p t : ℝ} (ht : Zone t) (hx : 0 ≤ x+t) (hd : 0.3 ≤ d)
    (hl : p + (x-0.245*1)^3/27 ≤ (a+(d-0.245)^3/27)*1^3)
    (hr : p + (x-0.2*1)^3/27 ≤ (a+(d-0.2)^3/27)*1^3) :
    p + bonus (x+t) ≤ a + bonus (d+t) := by
  obtain ⟨hl',hr'⟩ := ht
  unfold lo at hl'
  unfold hi at hr'
  rw [bonus_eq hx, bonus_eq (show 0 ≤ d+t by linarith)]
  rcases le_total x d with h | h
  · have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl'))
      (show 0 ≤ x+d+t-0.245 by linarith)
    linarith only [hh,hl]
  · have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr'))
      (show 0 ≤ x+d+t-0.2 by linarith)
    linarith only [hh,hr]

private theorem outside {x v c u p : ℝ} (hf : Feasible x v c u)
    (raw : p ≤ W*1^3)
    (marked : q ≤ x → p ≤ W*1^3 - (x-q*1)^2*(0.23*1-0.21152*(x-q*1)))
    (hl : p + (x-0.245*1)^3/27 ≤ (0.040068609+(0.307906-0.245)^3/27)*1^3)
    (hr : p + (x-0.2*1)^3/27 ≤ (0.040068609+(0.307906-0.2)^3/27)*1^3) :
    StepResult x v c p := by
  have hw : p ≤ W := by simpa using raw
  have low (t : ℝ) (ht : Zone t) : p + bonus (x+t) < trial₁ t := by
    rcases le_total (x+t) 0 with hx | hx
    · rw [bonus_zero hx, add_zero]
      exact hw.trans_lt (W_lt_trial₁ ht)
    · unfold trial₁
      linarith only [compare_cube ht hx (by norm_num) hl hr]
  refine ⟨⟨hf.xn, by linarith [hf.vn,hf.cn,hf.un,hf.total], hw, ?_⟩, ?_, ?_⟩
  · intro h; simpa [cap] using marked h
  · intro t ht
    apply (low t ht).trans
    unfold trial₀ trial₁
    linarith [bonus_mono (show (0.307906 : ℝ)+t ≤ 0.3081+t by linarith)]
  · exact fun t ht h => ((low t ht).not_ge h).elim

private theorem close_active {x v c : ℝ}
    (h : 0.02*((x-0.308)^2+(c-0.348)^2+(v-x+0.224*c)^2) ≤ 0.0000006) :
    Active x v c := by
  have hb : (x-0.308)^2 ≤ 0.00003 ∧ (c-0.348)^2 ≤ 0.00003 ∧
      (v-x+0.224*c)^2 ≤ 0.00003 := by
    have hu := sq_nonneg (x-0.308)
    have hv := sq_nonneg (c-0.348)
    have hw := sq_nonneg (v-x+0.224*c)
    refine ⟨?_,?_,?_⟩ <;> linarith
  obtain ⟨hx,hc,hv⟩ := hb
  have cp : 0.34 ≤ c := by nlinarith [sq_nonneg (c-0.342)]
  have cp' : 0 < c := by linarith
  refine ⟨by nlinarith [sq_nonneg (x-0.302)], by nlinarith [sq_nonneg (x-0.314)],
    cp, by nlinarith [sq_nonneg (c-0.354)], ?_, ?_⟩
  · apply (le_div_iff₀ cp').mpr
    unfold lo
    nlinarith [sq_nonneg (v-x+0.224*c+0.006)]
  · apply (div_le_iff₀ cp').mpr
    unfold hi
    nlinarith [sq_nonneg (v-x+0.224*c-0.006)]

private theorem central {x v c u : ℝ} (hf : Feasible x v c u) (hcut : c ≤ 0.95)
    (ha : 0 ≤ q*c+v-x) (hb : v-x ≤ -0.18*c) :
    StepResult x v c (core x v c u + (W*c^3 + 0.039*(q*c+v-x)^3)) := by
  have hw : core x v c u + (W*c^3 + 0.039*(q*c+v-x)^3) ≤ W := by
    simpa [core] using cone1_raw hf hcut ha hb
  refine ⟨⟨hf.xn, by linarith [hf.vn,hf.cn,hf.un,hf.total], hw, ?_⟩, ?_, ?_⟩
  · intro h; simpa [cap,core] using cone1_marked hf hcut ha hb h
  · intro t ht
    rcases le_total (x+t) 0 with hx|hx
    · rw [bonus_zero hx, add_zero]
      exact hw.trans_lt (W_lt_trial₀ ht)
    · unfold trial₀ core
      linarith only [compare_cube ht hx (by norm_num) (cone1_lo hf hcut ha hb)
        (cone1_hi hf hcut ha hb)]
  · intro t ht h
    have hx : 0 ≤ x+t := by
      by_contra! h'
      rw [bonus_zero h'.le, add_zero] at h
      exact (W_lt_trial₁ ht).not_ge (h.trans hw)
    have hp := compare_cube (x := x) (p := core x v c u + (W*c^3 + 0.039*(q*c+v-x)^3)
      + 0.02*1*((x-0.308*1)^2+(c-0.348*1)^2+(v-x+0.224*c)^2)) (a := 0.040069219)
      (d := 0.307906) ht hx (by norm_num)
      (by unfold core; linarith only [cone1_penalty_lo hf hcut ha hb])
      (by unfold core; linarith only [cone1_penalty_hi hf hcut ha hb])
    apply close_active
    unfold trial₁ at h
    linarith only [hp,h]

theorem step_caps {x v c u y : ℝ} (hf : Feasible x v c u) (hcut : c ≤ 0.95)
    (hy : Caps x v c y) : StepResult x v c (core x v c u + y) := by
  rcases le_total (q*c+v-x) 0 with hz|hz
  · have hh := hy.left hz
    exact (outside hf (cone0_raw hf hcut hz) (cone0_marked hf hcut hz)
      (cone0_lo hf hcut hz) (cone0_hi hf hcut hz)).weaken (add_le_add_right hh _)
  rcases le_total (v-x) (-0.18*c) with ha|ha
  · exact (central hf hcut hz ha).weaken (add_le_add_right (hy.short hz ha) _)
  rcases le_total (v-x) (0.05*c) with hb|hb
  · have hh := hy.mid ha hb
    exact (outside hf (cone2_raw hf hcut ha hb) (cone2_marked hf hcut ha hb)
      (cone2_lo hf hcut ha hb) (cone2_hi hf hcut ha hb)).weaken (add_le_add_right hh _)
  rcases le_total (v-x) (2*c) with he|he
  · have hh := hy.right hb he
    exact (outside hf (cone3_raw hf hcut hb he) (cone3_marked hf hcut hb he)
      (cone3_lo hf hcut hb he) (cone3_hi hf hcut hb he)).weaken (add_le_add_right hh _)
  · have hh := hy.far he
    exact (outside hf (cone4_raw hf hcut he) (cone4_marked hf hcut he)
      (cone4_lo hf hcut he) (cone4_hi hf hcut he)).weaken (add_le_add_right hh _)

theorem core_half {x v c u : ℝ} (hf : Feasible x v c u) :
    core x v c u ≤ (1-c)^2/2 := by
  obtain ⟨hx,hv,hc,hu,hs⟩ := hf
  have h₁ : x*(u+v) ≤ (1-c)^2/4 := by
    rw [show 1-c = x+(u+v) by linarith]
    nlinarith [sq_nonneg (x-(u+v))]
  have h₂ : c ≤ 1 := by linarith
  have h₃ : v^2 ≤ (1-c)^2 := by nlinarith
  unfold core
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx (add_nonneg hu hv)),
    mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (sq_nonneg v)]

theorem step_result {x v c u d p r b : ℝ} (hf : Feasible x v c u)
    (h : LineData d p r b) (hb : c*b ≤ v) :
    StepResult x v c (core x v c u + gain d p r b x v c) := by
  rcases le_total c 0.95 with hc|hc
  · exact step_caps hf hc (gain_caps h hf.cn)
  have hc' : c ≤ 1 := by linarith [hf.total,hf.xn,hf.vn,hf.un]
  have hx : x ≤ 0.05 := by linarith [hf.total,hf.vn,hf.un]
  have hw := large_child h hf.xn hc hc' hb (by linarith [hf.total,hf.xn,hf.un]) (core_half hf)
  have hzero (t : ℝ) (ht : Zone t) : bonus (x+t) = 0 := by
    have := ht.2; unfold hi at this
    apply bonus_zero; linarith
  refine ⟨⟨hf.xn,by linarith,hw,?_⟩,?_,?_⟩
  · unfold q; intro; linarith
  · intro t ht; rw [hzero t ht,add_zero]; exact hw.trans_lt (W_lt_trial₀ ht)
  · intro t ht h₁
    rw [hzero t ht,add_zero] at h₁
    exact ((W_lt_trial₁ ht).not_ge (h₁.trans hw)).elim

theorem terminal_bound {d a b p : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : d+a+b = 1)
    (h : p ≤ d*a*b + (0.2224992/6)*a^3 + (0.2403251/6)*b^3) :
    Bound d p := by
  have hf : Feasible d a b 0 := ⟨hd,ha,hb,le_rfl,by linarith⟩
  refine ⟨hd,by linarith,h.trans ?_,fun hq => h.trans ?_⟩
  · simpa using cone5_raw hf
  · simpa [cap] using cone5_marked hf hq

end Erdos837.Split
