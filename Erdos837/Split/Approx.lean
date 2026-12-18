import Erdos837.Split.Taylor

/-!
# Propagation of certified profile bounds

One link costs at most one twentieth of the previous uniform error
plus the four scalar residuals. The same link supplies the lower
witness at the new center.
-/

noncomputable section
namespace Erdos837.Split

structure Approx (G : Family) (j : Jet) (ε : ℝ) : Prop where
  upper : ∀ ⦃d p⦄, G d p → ∀ ⦃t⦄, Zone t → p+bonus (d+t) ≤ j.quad t + ε
  lower : ∃ d p, G d p ∧ j.a - ε ≤ p+bonus (d+j.t)

theorem initial_approx {G : Family} (hg : Good G) {t : ℝ} (ht : Zone t) :
    Approx G ⟨t,0.04009,0.0008⟩ 0.1 := by
  obtain ⟨hl,hh⟩ := ht
  unfold lo at hl
  unfold hi at hh
  constructor
  · intro d p hp s hs
    obtain ⟨hs₁,hs₂⟩ := hs
    unfold lo at hs₁
    unfold hi at hs₂
    have hu := bonus_mono (show d+s ≤ 1 by linarith [(hg.bound hp).le])
    have hr := (hg.bound hp).raw
    unfold W at hr
    rw [bonus_eq (show (0:ℝ) ≤ 1 by norm_num)] at hu
    dsimp [Jet.quad]
    linarith [sq_nonneg (s-t)]
  · obtain ⟨d,p,hp,h⟩ := hg.trial
    have hu := bonus_mono (show d+R ≤ 1 by unfold R; linarith [(hg.bound hp).le])
    rw [bonus_eq (show (0:ℝ) ≤ 1 by norm_num)] at hu
    have hb : 0 ≤ bonus (d+t) := by unfold bonus; positivity
    unfold L at h
    exact ⟨d,p,hp,by dsimp; linarith⟩

private theorem scale_error {x v c ε : ℝ} (ha : Active x v c) (he : 0 ≤ ε) :
    c^3*ε ≤ 0.05*ε := by
  apply mul_le_mul_of_nonneg_right _ he
  exact (pow_le_pow_left₀ ha.cp.le ha.chi 3).trans (by norm_num)

theorem Link.propagate {G : Family} {j k : Jet} {x₀ v₀ c₀ ε ε' : ℝ}
    (h : Link j k x₀ v₀ c₀) (hg : Good G) (hp : Approx G k ε)
    (he : 0 ≤ ε) (he' : 4*ρ + 0.05*ε ≤ ε') : Approx (Stage G) j ε' := by
  constructor
  · intro x y hy t ht
    have major (X Y : ℝ) (hw : Stage G X Y) (hb : trial₁ t ≤ Y + bonus (X+t)) :
        Y + bonus (X+t) ≤ j.quad t + ε' := by
      obtain ⟨v,c,u,d,p,hd,hf,hr,hup⟩ := step_upper hg hw
      have ha := hr.transmit t ht hb
      have hl := mul_le_mul_of_nonneg_left (hp.upper hd ha.next) (pow_nonneg ha.cp.le 3)
      linarith only [hup,hl,h.majorize hf ha ht,scale_error ha he,he']
    rcases le_total (trial₁ t) (y+bonus (x+t)) with hhi|hlo
    · exact major x y hy hhi
    obtain ⟨p,hp',h₀⟩ := step_trial hg
    have h₁ : trial₁ t ≤ p+bonus (0.307906+t) := add_le_add_left h₀ _
    exact (hlo.trans h₁).trans (major _ _ hp' h₁)
  · obtain ⟨d,p,hd,hl⟩ := hp.lower
    obtain ⟨hf,ha,ha'⟩ := h.active
    refine ⟨_,_,step_attain hg hf ha hd,?_⟩
    rw [ha', bonus_eq (show 0 ≤ x₀+j.t by
      have hh := h.zone.1; unfold lo at hh; linarith [h.xlo])]
    have hr : 0 ≤ ρ := by unfold ρ; positivity
    linarith only [h.height.1,mul_le_mul_of_nonneg_left hl (pow_nonneg ha.cp.le 3),
      hr,scale_error ha he,he']

theorem Approx.weaken {G : Family} {j : Jet} {ε ε' : ℝ} (h : Approx G j ε)
    (hle : ε ≤ ε') : Approx G j ε' where
  upper _ _ hd _ ht := (h.upper hd ht).trans (add_le_add_right hle _)
  lower := by
    obtain ⟨d,p,hd,h₀⟩ := h.lower
    exact ⟨d,p,hd,(sub_le_sub_left hle j.a).trans h₀⟩

end Erdos837.Split
