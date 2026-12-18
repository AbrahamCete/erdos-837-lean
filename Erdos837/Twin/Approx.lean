import Erdos837.Twin.Taylor

/-! # Propagation of the five-cycle profile enclosure -/

noncomputable section
namespace Erdos837.Twin
open Split (Family bonus bonus_eq bonus_mono)

structure Approx (G : Family) (j : Jet) (ε : ℝ) : Prop where
  upper : ∀ ⦃d p⦄, G d p → ∀ ⦃t⦄, Zone t → p+bonus (d+t) ≤ j.quad t + ε
  lower : ∃ d p, G d p ∧ j.a - ε ≤ p+bonus (d+j.t)

theorem initial_approx {G : Family} (hg : Good G) {t : ℝ} (ht : Zone t) :
    Approx G ⟨t,0.0404334,0.0005⟩ 0.1 := by
  constructor
  · intro d p hp s hs
    have hu := bonus_mono (show d+s ≤ 1 by linarith [(hg.bound hp).le,hs.2])
    have hr := (hg.bound hp).raw
    unfold W at hr
    rw [bonus_eq (show (0:ℝ) ≤ 1 by norm_num)] at hu
    dsimp [Jet.quad]
    linarith [sq_nonneg (s-t),hs.1,ht.2]
  · obtain ⟨d,p,hd,h⟩ := hg.trial
    have hu := bonus_mono (show d+R ≤ 1 by unfold R; linarith [(hg.bound hd).le])
    rw [bonus_eq (show (0:ℝ) ≤ 1 by norm_num)] at hu
    have hb : 0 ≤ bonus (d+t) := by unfold bonus; positivity
    unfold L at h
    exact ⟨d,p,hd,by dsimp; linarith⟩

private theorem scale_error {d z x v c ε : ℝ} (ha : Active d z x v c) (he : 0 ≤ ε) :
    c^3*ε ≤ 0.017*ε := by
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ ha.pos.le ha.high 3).trans (by norm_num)) he

theorem Link.propagate {G : Family} {j k : Jet} {d₀ z₀ x₀ v₀ c₀ ε ε' : ℝ}
    (h : Link j k d₀ z₀ x₀ v₀ c₀) (hg : Good G) (hp : Approx G k ε)
    (he : 0 ≤ ε) (he' : 5*ρ + 0.017*ε ≤ ε') : Approx (Stage G) j ε' := by
  constructor
  · intro d y hy t ht
    obtain ⟨D,z,x,v,c,a,p,hd,hf,ha,hup⟩ := active_upper hg ht hy
    have hl := mul_le_mul_of_nonneg_left (hp.upper hd ha.next) (pow_nonneg hf.cn 3)
    linarith only [hup,hl,h.majorize hf ha ht,scale_error ha he,he']
  · obtain ⟨d,p,hd,hl⟩ := hp.lower
    obtain ⟨hf,ha,ha'⟩ := h.active
    refine ⟨_,_,step_attain hg hf ha hd,?_⟩
    rw [ha', bonus_eq (show 0 ≤ d₀+j.t by linarith [h.zone.1,(abs_le.mp h.hd).1])]
    have hr : 0 ≤ ρ := by unfold ρ; positivity
    linarith only [h.height.1,mul_le_mul_of_nonneg_left hl (pow_nonneg hf.cn 3),
      hr,scale_error ha he,he']

theorem Approx.weaken {G : Family} {j : Jet} {ε ε' : ℝ} (h : Approx G j ε)
    (hle : ε ≤ ε') : Approx G j ε' where
  upper _ _ hd _ ht := (h.upper hd ht).trans (add_le_add_right hle _)
  lower := by
    obtain ⟨d,p,hd,h₀⟩ := h.lower
    exact ⟨d,p,hd,(sub_le_sub_left hle j.a).trans h₀⟩

end Erdos837.Twin
