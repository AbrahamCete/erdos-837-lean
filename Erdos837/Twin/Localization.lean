import Erdos837.Twin.Chain
import Erdos837.Twin.Outer
import Erdos837.Twin.Certificates.Top0
import Erdos837.Twin.Certificates.Top1
import Erdos837.Twin.Certificates.Top2l
import Erdos837.Twin.Certificates.Top2r
import Erdos837.Twin.Certificates.Top3
import Erdos837.Twin.Certificates.Top4

/-! # Forcing the transmitting region, uniformly over admissible caps -/

noncomputable section
namespace Erdos837.Twin
open Certificate
open Split (angle gain)

variable {u b z x v c a m y : ℝ}

private def Localizes (u x v c y : ℝ) : Prop :=
  (A₀ ≤ y → Transmits u x v c) ∧ (F₀ ≤ y + A₁*u^3 → Transmits u x v c)

private theorem Localizes.weaken {w : ℝ} (h : Localizes u x v c y) (hw : w ≤ y) :
    Localizes u x v c w :=
  ⟨fun h₀ => h.1 (h₀.trans hw),fun h₀ => h.2 (h₀.trans (add_le_add_left hw _))⟩

private theorem exterior (ha : y ≤ 0.0404300739*1^3) (hf : y + 0.0404301*u^3 ≤ 0.0404309449*1^3) :
    Localizes u x v c y := by
  constructor
  · intro h; unfold A₀ at h; exfalso; linarith
  · intro h; unfold F₀ A₁ at h; exfalso; linarith

private theorem interior
    (hl : (u-0.028)^2+(c-0.246)^2+(x-0.181)^2+(v-0.142)^2 ≤ 0.00006)
    (ht : (v-x+0.168*c)*(v-x+0.115*c) < 0) : Transmits u x v c := by
  have hu := sq_nonneg (u-0.028)
  have hc := sq_nonneg (c-0.246)
  have hx := sq_nonneg (x-0.181)
  have hv := sq_nonneg (v-0.142)
  have hc' : 0.237 ≤ c := by nlinarith
  have hc₁ : c ≤ 0.255 := by nlinarith
  have hp : 0 < c := by linarith
  refine ⟨by nlinarith,by nlinarith,hc',hc₁,?_,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · have hx' : 0.17 ≤ x := by nlinarith
    have hv' : 0.13 ≤ v := by nlinarith
    linarith
  · by_contra! h'
    exact ht.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  · by_contra! h'
    exact ht.not_ge (mul_nonneg (by linarith) (by linarith))

private theorem middle (hf : Outer u b z x v c) (hcut : c ≤ 0.95)
    (ha : 0 ≤ 0.207*c+v-x) (hb : v-x ≤ -0.1*c) :
    Localizes u x v c (outer u b z x v c + (W*c^3+0.049*(0.207*c+v-x)^3)) := by
  rcases le_total 0.1 u with hu|hu
  · exact exterior (outer1a_far hf hcut ha hb hu) (outer1f_far hf hcut ha hb hu)
  constructor
  · intro h
    unfold A₀ outer at h
    exact interior (by linarith only [h,outer1a_loss hf hcut ha hb hu])
      (by linarith only [h,outer1a_angle hf hcut ha hb hu])
  · intro h
    unfold F₀ A₁ outer at h
    exact interior (by linarith only [h,outer1f_loss hf hcut ha hb hu])
      (by linarith only [h,outer1f_angle hf hcut ha hb hu])

private theorem localizes (hf : Outer u b z x v c) (hcut : c ≤ 0.95)
    (hy : Caps 0.207 0.049 x v c y) : Localizes u x v c (outer u b z x v c + y) := by
  rcases le_total (0.207*c+v-x) 0 with h|h
  · exact (exterior (outer0a hf hcut h) (outer0f hf hcut h)).weaken
      (add_le_add_right (hy.left h) _)
  rcases le_total (v-x) (-0.1*c) with ha|ha
  · exact (middle hf hcut h ha).weaken (add_le_add_right (hy.short h ha) _)
  rcases le_total (v-x) (0.05*c) with hb|hb
  · rcases le_total c 0.5 with hc|hc
    · exact (exterior (outer2la hf hcut ha hb hc) (outer2lf hf hcut ha hb hc)).weaken
        (add_le_add_right (hy.mid ha hb) _)
    · exact (exterior (outer2ra hf hcut ha hb hc) (outer2rf hf hcut ha hb hc)).weaken
        (add_le_add_right (hy.mid ha hb) _)
  rcases le_total (v-x) (2*c) with he|he
  · exact (exterior (outer3a hf hcut hb he) (outer3f hf hcut hb he)).weaken
      (add_le_add_right (hy.right hb he) _)
  · exact (exterior (outer4a hf hcut he) (outer4f hf hcut he)).weaken
      (add_le_add_right (hy.far he) _)

theorem outer_half (hf : Outer u b z x v c) (ha : a ≤ A₁) :
    outer u b z x v c + a*u^3 ≤ (1-c)^2/2 := by
  obtain ⟨hu,hb,hz,hx,hv,hc,hs⟩ := hf
  unfold outer
  rw [show 1-c = u+b+z+x+v by linarith]
  have h₁ := mul_le_of_le_one_right (mul_nonneg hx hz) (show u+v ≤ 1 by linarith)
  have h₂ := mul_le_of_le_one_right (mul_nonneg hb hv) (show u+z ≤ 1 by linarith)
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ x*b+u*b+b*z+x*v)
    (show c ≤ 1 by linarith)
  have h₄ : a*u^3 ≤ u^2/2 := by
    have he := mul_le_mul_of_nonneg_right ha (pow_nonneg hu 3)
    unfold A₁ at he
    linarith [mul_le_of_le_one_right (sq_nonneg u) (show u ≤ 1 by linarith),sq_nonneg u]
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg b,sq_nonneg z,sq_nonneg x,sq_nonneg v,
    mul_nonneg hu hz,mul_nonneg hu hx,mul_nonneg hu hv,mul_nonneg hz hv]

theorem localize {d p r w : ℝ} (hm : Mode a m) (hf : Outer u b z x v c)
    (hd : LineData d p r w) (ht : Tight d p) (hw : c*w ≤ v)
    (hy : m ≤ outer u b z x v c + gain d p r w x v c + a*u^3) :
    Transmits u x v c := by
  rcases le_total c 0.95 with hc|hc
  · have h := localizes hf hc (tight_caps hd ht hf.cn)
    cases hm with
    | plain => exact h.1 (by simpa using hy)
    | capped _ hu => exact h.2 (hy.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right hu (pow_nonneg hf.un 3)) _))
  · obtain ⟨_,ha,hm'⟩ := hm.bounds
    have hl := large_child hd hf.xn hc
      (by linarith [hf.un,hf.bn,hf.zn,hf.xn,hf.vn,hf.total]) hw
      (by linarith [hf.un,hf.bn,hf.zn,hf.xn,hf.total]) (outer_half hf ha)
    exfalso
    linarith

end Erdos837.Twin
