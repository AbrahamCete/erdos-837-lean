import Erdos837.Graph

/-!
# Lagrangians of subgraphs

Injectively relabelling a graph does not change its Lagrangian, even if
the target has extra isolated vertices. Consequently the local bound for
induced graphs in a common ambient type is exactly the bound for arbitrary
subgraphs on at most the prescribed number of vertices.
-/

noncomputable section
namespace Erdos837
open Finset

variable {V W : Type} {H : Finset (Finset V)} {G : Finset (Finset W)} {α : ℝ}

/-- Injective relabelling, with no edges added on the unused vertices. -/
def relabel (H : Finset (Finset V)) (f : V ↪ W) : Finset (Finset W) :=
  H.map (Finset.mapEmbedding f).toEmbedding

theorem mem_relabel {f : V ↪ W} {e : Finset W} :
    e ∈ relabel H f ↔ ∃ a ∈ H, a.map f = e := mem_map

theorem relabel_uniform (hu : H.IsUniform 3) (f : V ↪ W) :
    (relabel H f).IsUniform 3 := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_relabel.mp he
  rw [card_map,hu a ha]

theorem score_relabel (H : Finset (Finset V)) (f : V ↪ W) (w : W → ℝ) :
    score (relabel H f) w = score H (fun i ↦ w (f i)) := by
  unfold score relabel
  rw [sum_map]
  exact sum_congr rfl fun e _ => prod_map e f w

section
variable [Fintype V] [Fintype W]

theorem lagrangian_nonneg (H : Finset (Finset V)) : 0 ≤ lagrangian H := by
  apply le_csSup _ (Set.mem_insert _ _)
  exact ((compact_weights V).image (continuous_const.mul (score_continuous H))).bddAbove.insert _

theorem lagrangian_le (ha : 0 ≤ α) (h : ∀ w ∈ weights V, 6*score H w ≤ α) :
    lagrangian H ≤ α := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨w,hw,rfl⟩)
  · exact ha
  · exact h w hw

theorem lagrangian_mono {K : Finset (Finset V)} (hk : H ⊆ K) :
    lagrangian H ≤ lagrangian K := by
  refine lagrangian_le (lagrangian_nonneg _) fun w hw => ?_
  apply le_trans _ (le_lagrangian hw K)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hk
    fun _ _ _ => prod_nonneg fun i _ => hw.1 i) (by norm_num)

theorem lagrangian_relabel (hu : H.IsUniform 3) (f : V ↪ W) :
    lagrangian (relabel H f) = lagrangian H := by
  apply le_antisymm
  · refine lagrangian_le (lagrangian_nonneg _) fun w hw => ?_
    rw [score_relabel]
    rcases isEmpty_or_nonempty V with h | h
    · have he : H = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨i,_⟩ := card_pos.mp (show 0 < e.card by rw [hu e he]; decide)
        exact isEmptyElim i
      rw [he,show score (∅ : Finset (Finset V)) (fun i ↦ w (f i)) = 0 by simp [score],mul_zero]
      exact lagrangian_nonneg _
    have ht : ∑ i, w (f i) ≤ 1 := by
      rw [← sum_map univ f w]
      exact (sum_le_univ_sum_of_nonneg hw.1).trans_eq hw.2
    obtain ⟨x,hx,he⟩ := normalize (fun i => hw.1 (f i))
    have hw' : (fun i ↦ w (f i)) = (fun i ↦ (∑ j, w (f j)) * x i) := funext he
    rw [hw',score_scale hu,mul_left_comm]
    apply le_trans _ (le_lagrangian hx H)
    exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (score_nonneg H hx.1))
      (by simpa using pow_le_pow_left₀ (sum_nonneg fun i _ => hw.1 (f i)) ht 3)
  · refine lagrangian_le (lagrangian_nonneg _) fun w hw => ?_
    let x := Function.extend f w (fun _ ↦ 0)
    have he (i : V) : x (f i) = w i := f.injective.extend_apply _ _ _
    have hz (i : W) (hi : i ∉ Set.range f) : x i = 0 := Function.extend_apply' _ _ _ hi
    have hx : x ∈ weights W := by
      refine ⟨fun i => ?_,(Fintype.sum_of_injective f f.injective w x hz
        (fun i => (he i).symm)).symm.trans hw.2⟩
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j,rfl⟩ := hi
        exact (hw.1 j).trans_eq (he j).symm
      · exact le_of_eq (hz i hi).symm
    simpa only [score_relabel,he] using le_lagrangian hx (relabel H f)

end

/-- Small subgraphs need not be induced and can use their own vertex type.
The embedding witnesses containment, not equality, of the edge sets. -/
def LocalBound (G : Finset (Finset W)) (m : ℕ) (α : ℝ) : Prop :=
  ∀ k ≤ m, ∀ H : Finset (Finset (Fin k)), H.IsUniform 3 →
    ∀ f : Fin k ↪ W, (∀ e ∈ H, e.map f ∈ G) → lagrangian H ≤ α

theorem LocalBound.iff_induced [DecidableEq W] [Fintype W] (hu : G.IsUniform 3) (m : ℕ) :
    LocalBound G m α ↔
      ∀ U : Finset W, U.card ≤ m → lagrangian (G.hypergraphInduce U) ≤ α := by
  constructor
  · intro h U hU
    let f : Fin U.card ↪ W :=
      U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    have hf : univ.map f = U := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact (U.equivFin.symm j).property
      · intro hi
        refine mem_map.mpr ⟨U.equivFin ⟨i,hi⟩,mem_univ _,?_⟩
        exact congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨i,hi⟩)
    let H := G.preimage (Finset.map f) (map_injective f).injOn
    have hh : H.IsUniform 3 := by
      intro e he
      simpa using hu (e.map f) (mem_preimage.mp he)
    have hg : G.hypergraphInduce U = relabel H f := by
      ext e
      rw [mem_relabel,hypergraphInduce,mem_filter]
      constructor
      · rintro ⟨he,hsub⟩
        rw [← hf] at hsub
        obtain ⟨a,_,rfl⟩ := subset_map_iff.mp hsub
        exact ⟨a,mem_preimage.mpr he,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        refine ⟨mem_preimage.mp ha,?_⟩
        exact (map_subset_map.mpr (subset_univ _)).trans (subset_of_eq hf)
    rw [hg,lagrangian_relabel hh]
    exact h _ hU _ hh f (fun _ he => mem_preimage.mp he)
  · intro h k hk H hh f he
    have hs : relabel H f ⊆ G.hypergraphInduce (univ.map f) := by
      intro e hi
      obtain ⟨a,ha,rfl⟩ := mem_relabel.mp hi
      exact mem_filter.mpr ⟨he a ha,map_subset_map.mpr (subset_univ _)⟩
    rw [← lagrangian_relabel hh f]
    exact (lagrangian_mono hs).trans (h _ (by simpa using hk))

end Erdos837
