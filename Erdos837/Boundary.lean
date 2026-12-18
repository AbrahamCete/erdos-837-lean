import Erdos837.Pair

/-!
# Transferring a jump from α⋆ to 2/9

The argument works directly with the sequence quantifiers. It does not
assume a converse to the local non-jump criterion. In fact it transfers
the full size of the strict gap.
-/

noncomputable section
namespace Erdos837
open Finset Filter Topology Hypergraph

namespace Pair

variable {v : ℕ → ℕ} {G : (n : ℕ) → Finset (Finset (Fin (v n)))}
    {K : (n : ℕ) → Finset (Finset (Fin (extended (v n))))}

theorem boost (hv : Tendsto v atTop atTop) (he : ∀ n, Extension (G n) (K n))
    (h : 2/9 < atTop.liminf (fun n ↦ edgeDensity 3 (G n))) :
    alphaStar < atTop.liminf (fun n ↦ edgeDensity 3 (K n)) := by
  obtain ⟨z,hz,hz'⟩ := exists_between h
  have hz₀ : ∀ᶠ n in atTop, z < edgeDensity 3 (G n) :=
    eventually_lt_of_lt_liminf hz' (isBoundedUnder_of_eventually_ge
      (a := 0) (Eventually.of_forall fun _ => by unfold edgeDensity; positivity))
  obtain ⟨b,hb,hb'⟩ := exists_between (blend_gt hz)
  have hc : Tendsto (fun n ↦ corr (v n) * z) atTop (𝓝 z) := by
    simpa [Function.comp_def] using (corr_tendsto.comp hv).mul_const z
  have hs : Tendsto (fun n ↦ (v n : ℝ) / extended (v n)) atTop (𝓝 opt) :=
    share_tendsto.comp hv
  have ht : Tendsto (fun n ↦ blend (corr (v n) * z) ((v n : ℝ) / extended (v n)))
      atTop (𝓝 (blend z opt)) :=
    ((hs.const_mul _).mul ((tendsto_const_nhds.sub hs).pow 2)).add (hc.mul (hs.pow 3))
  apply hb.trans_le
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _
    (Eventually.of_forall fun n => graph_density_le (he n).uniform))
  filter_upwards [ht.eventually_const_lt hb', hz₀, hv.eventually (eventually_ge_atTop 3)]
    with n hn hz hn₃
  have hk : 3 ≤ extended (v n) := by unfold extended; omega
  apply hn.le.trans
  calc
    _ ≤ blend (corr (v n) * edgeDensity 3 (G n)) ((v n:ℝ) / extended (v n)) := by
      unfold blend
      gcongr
      · exact (corr_pos hn₃).le
    _ = _ := ((he n).total_density hn₃).symm
    _ ≤ _ := mul_le_of_le_one_left (by unfold edgeDensity; positivity) (corr_le_one hk)

end Pair

open Pair

theorem transfer_gap {β : ℝ} (hb : alphaStar < β)
    (hj : HasDensityJump 3 alphaStar β true) :
    HasDensityJump 3 (2/9) (2/9 + (β - alphaStar)) true := by
  intro v hv G hu hg
  choose K he using fun n => extension (hu n)
  obtain ⟨S,hs,hk⟩ := hj (fun n ↦ extended (v n)) (extended_tendsto.comp hv)
    K (fun n => (he n).uniform) (boost hv he hg)
  let d (n : ℕ) := ((K n).hypergraphInduce (S n)).card / ((S n).card.choose 3 : ℝ)
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hk
  obtain ⟨b,hb',hb''⟩ := exists_between hγ
  have hd : ∀ᶠ n in atTop, γ < d n :=
    eventually_lt_of_lt_liminf hγ' (isBoundedUnder_of_eventually_ge
      (a := 0) (Eventually.of_forall fun _ => by positivity))
  have hc : Tendsto (fun n ↦ corr (S n).card * γ) atTop (𝓝 γ) := by
    simpa [Function.comp_def] using (corr_tendsto.comp hs).mul_const γ
  choose U hU hbd using fun n => (he n).restrict_bound (hu n) (S n)
  let δ := b - alphaStar
  have hδ : 0 < δ := sub_pos.mpr (hb.trans hb')
  let u (n : ℕ) := ((G n).hypergraphInduce (U n)).card / ((U n).card.choose 3 : ℝ)
  have hsize : ∀ᶠ n in atTop, 2/9 + δ < u n ∧ δ * (S n).card < (U n).card := by
    filter_upwards [hd, hc.eventually_const_lt hb'', hs.eventually (eventually_ge_atTop 3)]
      with n hγn hbn hn
    have hp : (0 : ℝ) < (S n).card := by exact_mod_cast (show 0 < (S n).card by omega)
    have hshare : ((U n).card:ℝ) / (S n).card ≤ 1 := by
      rw [div_le_iff₀ hp,one_mul]
      exact_mod_cast hU n
    have hy : alphaStar + δ < blend (u n) (((U n).card:ℝ) / (S n).card) := by
      rw [show alphaStar + δ = b by unfold δ; ring]
      exact hbn.trans ((mul_lt_mul_of_pos_left hγn (corr_pos hn)).trans_le (hbd n hn))
    have hx := extract (by positivity) hshare (density_le_one (induced_le (hu n) (U n))) hδ hy
    exact ⟨hx.1, (lt_div_iff₀ hp).mp hx.2⟩
  refine ⟨U, ?_, ?_⟩
  · rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono' atTop (hsize.mono fun _ h => h.2.le)
      (((tendsto_natCast_atTop_iff (R := ℝ)).mpr hs).const_mul_atTop hδ)
  · have hδ' : 2/9 + (β - alphaStar) < 2/9 + δ := by unfold δ; linarith
    apply hδ'.trans_le
    exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _
      (Eventually.of_forall fun n => density_le_one (induced_le (hu n) (U n))))
      (hsize.mono fun n h => h.1.le)

/-- The boundary implication in Section 7. Both occurrences use the strict
input convention of Formal Conjectures. -/
theorem boundary_reduction
    (h : ∃ β > (189 + 15 * Real.sqrt 5) / 961,
      Hypergraph.HasDensityJump 3 ((189 + 15 * Real.sqrt 5) / 961) β true) :
    ∃ β > (2/9 : ℝ), Hypergraph.HasDensityJump 3 (2/9) β true := by
  obtain ⟨β,hb,hj⟩ := h
  exact ⟨_, lt_add_of_pos_right _ (sub_pos.mpr hb), transfer_gap hb hj⟩

end Erdos837
