import Erdos837.Twin.Envelope
import Erdos837.Twin.Certificates.Step0
import Erdos837.Twin.Certificates.Step1
import Erdos837.Twin.Certificates.Step2
import Erdos837.Twin.Certificates.Step3
import Erdos837.Twin.Certificates.Step4

/-!
# Localization and the first strict comparison for the five-cycle step

Two fixed trial marks suffice. The difference of the two active bonus
cubics is monotone on the relevant subinterval, so only its endpoint
comparisons need certificates.
-/

noncomputable section
namespace Erdos837.Twin
open Certificate
open Split (bonus bonus_eq bonus_zero gain angle)

structure StepResult (d z x v c y : ℝ) : Prop where
  bound : Bound d y
  tight : Tight d y
  gap : ∀ t, Zone t → y + bonus (d+t) + 1/10^8 ≤ trial₀ t
  transmit : ∀ t, Zone t → trial₁ t ≤ y + bonus (d+t) → Active d z x v c

variable {d z x v c y : ℝ}

theorem StepResult.weaken {w : ℝ} (h : StepResult d z x v c y) (hw : w ≤ y) :
    StepResult d z x v c w where
  bound := ⟨h.bound.nonneg,h.bound.le,hw.trans h.bound.raw,
    fun hd => hw.trans (h.bound.marked hd),by linarith [h.bound.endpoint]⟩
  tight hd := hw.trans (h.tight hd)
  gap t ht := by linarith [h.gap t ht]
  transmit t ht hs := h.transmit t ht (hs.trans (add_le_add_left hw _))

private theorem compare_cube {a w t : ℝ} (ht : Zone t) (hd : 0 ≤ d+t) (ha : 0.2 ≤ a)
    (hl : y + (d-0.168*1)^3/27 ≤ (w+(a-0.168)^3/27)*1^3)
    (hr : y + (d-0.115*1)^3/27 ≤ (w+(a-0.115)^3/27)*1^3) :
    y + bonus (d+t) ≤ w + bonus (a+t) := by
  obtain ⟨h₁,h₂⟩ := ht
  rw [bonus_eq hd, bonus_eq (show 0 ≤ a+t by linarith)]
  rcases le_total d a with h|h
  · have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁))
      (show 0 ≤ d+a+t-0.168 by linarith)
    linarith only [hh,hl]
  · have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂))
      (show 0 ≤ d+a+t-0.115 by linarith)
    linarith only [hh,hr]

private theorem outside (hf : Feasible d z x v c)
    (raw : y ≤ W*1^3)
    (marked : 0.207 ≤ d → y ≤ W*1^3-0.06*1*(d-0.207*1)^2)
    (he : y+(d+0.05*1)^3/27 ≤ 0.042885*1^3)
    (hl : y+(d-0.168*1)^3/27 ≤ (0.04042188+(0.209933-0.168)^3/27)*1^3)
    (hr : y+(d-0.115*1)^3/27 ≤ (0.04042188+(0.209933-0.115)^3/27)*1^3) :
    StepResult d z x v c y := by
  have hw : y ≤ W := by simpa using raw
  have hm : Tight d y := fun hd => by simpa using marked hd
  have low (t : ℝ) (ht : Zone t) : y + bonus (d+t) < trial₁ t := by
    rcases le_total (d+t) 0 with hd|hd
    · rw [bonus_zero hd, add_zero]
      linarith [trial_gap ht]
    · unfold trial₁
      linarith only [compare_cube ht hd (by norm_num) hl hr]
  refine ⟨hm.bound hf.dn (by linarith [hf.zn,hf.xn,hf.vn,hf.cn,hf.total]) hw
    (by simpa using he), hm, ?_, fun t ht h => ((low t ht).not_ge h).elim⟩
  intro t ht
  linarith only [low t ht,trial_order ht]

private theorem close_active
    (h : 0.012*((d-0.21)^2+(z-0.173)^2+(x-0.205)^2+(v-0.171)^2+(c-0.241)^2)
      ≤ 0.00000216)
    (ht : (v-x+0.168*c)*(v-x+0.115*c) < 0) : Active d z x v c := by
  have close (a : ℝ) (ha : a^2 ≤ 0.00018) : |a| ≤ 0.014 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hd := sq_nonneg (d-0.21)
  have hz := sq_nonneg (z-0.173)
  have hx := sq_nonneg (x-0.205)
  have hv := sq_nonneg (v-0.171)
  have hc := sq_nonneg (c-0.241)
  have hc' := close (c-0.241) (by linarith)
  have hp : 0 < c := by linarith [(abs_le.mp hc').1]
  refine ⟨close _ (by linarith),close _ (by linarith),close _ (by linarith),
    close _ (by linarith),hc', (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · by_contra! h'
    exact ht.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  · by_contra! h'
    exact ht.not_ge (mul_nonneg (by linarith) (by linarith))

private theorem central (hf : Feasible d z x v c) (hcut : c ≤ 0.95)
    (ha : 0 ≤ 0.24*c+v-x) (hb : v-x ≤ -0.1*c) :
    StepResult d z x v c (core d z x v c + (W*c^3 + 0.055*(0.24*c+v-x)^3)) := by
  let y := core d z x v c + (W*c^3 + 0.055*(0.24*c+v-x)^3)
  have hw : y ≤ W := by simpa [y,core] using step1_raw hf hcut ha hb
  have hm : Tight d y := fun hd => by simpa [y,core] using step1_marked hf hcut ha hb hd
  refine ⟨hm.bound hf.dn (by linarith [hf.zn,hf.xn,hf.vn,hf.cn,hf.total]) hw
    (by simpa [y,core] using step1_end hf hcut ha hb),hm,?_,?_⟩
  · intro t ht
    rcases le_total (d+t) 0 with hd|hd
    · rw [bonus_zero hd,add_zero]
      change y + _ ≤ _
      linarith [trial_gap ht,trial_order ht]
    · unfold trial₀ core
      linarith only [compare_cube ht hd (by norm_num)
        (step1_lo hf hcut ha hb) (step1_hi hf hcut ha hb)]
  · intro t ht h
    change trial₁ t ≤ y + _ at h
    have hd : 0 ≤ d+t := by
      by_contra! h'
      rw [bonus_zero h'.le, add_zero] at h
      linarith [trial_gap ht]
    have hl := compare_cube (y := y +
        0.012*((d-0.21)^2+(z-0.173)^2+(x-0.205)^2+(v-0.171)^2+(c-0.241)^2))
      (w := 0.04042405) (a := 0.209933) ht hd (by norm_num)
      (by unfold y core; linarith only [step1_loss_lo hf hcut ha hb])
      (by unfold y core; linarith only [step1_loss_hi hf hcut ha hb])
    have hr := compare_cube (y := y + 0.04*(v-x+0.168*c)*(v-x+0.115*c))
      (w := 0.04042188) (a := 0.209933) ht hd (by norm_num)
      (by unfold y core; linarith only [step1_angle_lo hf hcut ha hb])
      (by unfold y core; linarith only [step1_angle_hi hf hcut ha hb])
    unfold trial₁ at h
    exact close_active (by linarith only [hl,h]) (by linarith only [hr,h])

theorem step_caps (hf : Feasible d z x v c) (hcut : c ≤ 0.95)
    (hy : Caps 0.24 0.055 x v c y) : StepResult d z x v c (core d z x v c + y) := by
  rcases le_total (0.24*c+v-x) 0 with h|h
  · exact (outside hf (step0_raw hf hcut h) (step0_marked hf hcut h) (step0_end hf hcut h)
      (step0_lo hf hcut h) (step0_hi hf hcut h)).weaken (add_le_add_right (hy.left h) _)
  rcases le_total (v-x) (-0.1*c) with ha|ha
  · exact (central hf hcut h ha).weaken (add_le_add_right (hy.short h ha) _)
  rcases le_total (v-x) (0.05*c) with hb|hb
  · exact (outside hf (step2_raw hf hcut ha hb) (step2_marked hf hcut ha hb)
      (step2_end hf hcut ha hb) (step2_lo hf hcut ha hb) (step2_hi hf hcut ha hb)).weaken
        (add_le_add_right (hy.mid ha hb) _)
  rcases le_total (v-x) (2*c) with he|he
  · exact (outside hf (step3_raw hf hcut hb he) (step3_marked hf hcut hb he)
      (step3_end hf hcut hb he) (step3_lo hf hcut hb he) (step3_hi hf hcut hb he)).weaken
        (add_le_add_right (hy.right hb he) _)
  · exact (outside hf (step4_raw hf hcut he) (step4_marked hf hcut he) (step4_end hf hcut he)
      (step4_lo hf hcut he) (step4_hi hf hcut he)).weaken (add_le_add_right (hy.far he) _)

theorem core_half (hf : Feasible d z x v c) : core d z x v c ≤ (1-c)^2/2 := by
  obtain ⟨hd,hz,hx,hv,hc,hs⟩ := hf
  unfold core
  rw [show 1-c = d+z+x+v by linarith]
  have h₁ := mul_le_of_le_one_right (mul_nonneg hd hz) (show v+c ≤ 1 by linarith)
  have h₂ := mul_le_of_le_one_right (mul_nonneg hd hx) (show c ≤ 1 by linarith)
  have h₃ := mul_le_of_le_one_right (mul_nonneg hx hv) (show z+c ≤ 1 by linarith)
  linarith only [h₁,h₂,h₃,sq_nonneg (d+v),sq_nonneg (z+x),mul_nonneg hz hv]

theorem step_result {a p r b : ℝ} (hf : Feasible d z x v c)
    (h : LineData a p r b) (hb : c*b ≤ v) :
    StepResult d z x v c (core d z x v c + gain a p r b x v c) := by
  rcases le_total c 0.95 with hc|hc
  · exact step_caps hf hc (gain_caps h hf.cn)
  have hc' : c ≤ 1 := by linarith [hf.total,hf.dn,hf.zn,hf.xn,hf.vn]
  have hd : d ≤ 0.05 := by linarith [hf.total,hf.zn,hf.xn,hf.vn]
  have hw := large_child h hf.xn hc hc' hb (by linarith [hf.total,hf.dn,hf.zn,hf.xn]) (core_half hf)
  have hzero (t : ℝ) (ht : Zone t) : bonus (d+t) = 0 := bonus_zero (by linarith [ht.2])
  have hm : Tight d (core d z x v c + gain a p r b x v c) := by intro; linarith
  refine ⟨hm.bound hf.dn (by linarith) hw ?_,hm,?_,?_⟩
  · unfold W at hw
    linarith [pow_le_pow_left₀ (by linarith [hf.dn] : 0 ≤ d+0.05)
      (by linarith : d+0.05 ≤ 0.1) 3]
  · intro t ht
    rw [hzero t ht,add_zero]
    linarith [trial_gap ht,trial_order ht]
  · intro t ht h₁
    rw [hzero t ht,add_zero] at h₁
    exfalso
    linarith [trial_gap ht]

end Erdos837.Twin
