import Erdos837.Density

/-! # Local and right-accumulation non-jump criteria

The host sequence in each contradiction consists of blow-ups of one
fixed graph. In the local criterion the sampling order is chosen *before*
choosing this graph. No uniformity of the gaps above the threshold is used.
-/

noncomputable section
namespace Erdos837
open Finset Filter Topology Hypergraph

variable {V : Type*} [Fintype V] {H : Finset (Finset V)} {α β : ℝ}

theorem le_lagrangian {w : V → ℝ} (hw : w ∈ weights V) (H : Finset (Finset V)) :
    6 * score H w ≤ lagrangian H := by
  unfold lagrangian
  refine le_csSup ?_ (Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩)
  exact ((compact_weights V).image (continuous_const.mul (score_continuous H))).bddAbove.insert _

theorem jump_forces_subset [DecidableEq V] (hj : HasDensityJump 3 α β true)
    (hu : H.IsUniform 3) {w : V → ℝ} (hw : w ∈ weights V) (ha : α < 6 * score H w)
    (k : ℕ) :
    ∃ (n : ℕ) (f : Fin n → V) (S : Finset (Fin n)), k ≤ S.card ∧
      β < ((blow H (fiber f)).hypergraphInduce S).card / (S.card.choose 3 : ℝ) := by
  obtain ⟨v,f,hv,hf⟩ := blowup_sequence hu hw
  obtain ⟨S,hS,hb⟩ := hj v hv (fun n ↦ blow H (fiber (f n)))
    (fun n => blow_uniform hu (separated_fiber (f n))) (by simpa [hf.liminf_eq] using ha)
  have he := eventually_lt_of_lt_liminf hb
    (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity))
  obtain ⟨n,hs,hh⟩ := ((hS.eventually (eventually_ge_atTop k)).and he).exists
  exact ⟨v n, f n, S n, hs, hh⟩

theorem large_order (hab : α < β) :
    ∀ᶠ n in atTop, 3 ≤ n ∧ α < corr n * β := by
  have hc : Tendsto (fun n ↦ corr n * β) atTop (𝓝 β) := by
    simpa using corr_tendsto.mul_const β
  exact (eventually_ge_atTop 3).and (hc.eventually_const_lt hab)

theorem score_projected [DecidableEq V] (H : Finset (Finset V))
    {n : ℕ} (f : Fin n → V) (T : Finset (Fin n)) :
    score (H.hypergraphInduce (T.image f)) (masses f T) = score H (masses f T) := by
  refine sum_subset (filter_subset _ _) ?_
  intro e he hne
  have hs : ¬ e ⊆ T.image f := fun h => hne (mem_filter.mpr ⟨he,h⟩)
  obtain ⟨i,hi,hni⟩ := not_subset.mp hs
  have hz : fiber f i ∩ T = ∅ := by
    rw [fiber_inter, filter_eq_empty_iff]
    exact fun j hj hj' => hni (mem_image.mpr ⟨j,hj,hj'⟩)
  exact prod_eq_zero hi (by simp [masses,hz])

/-- Frankl–Rödl local non-jump criterion. It suffices to check induced subgraphs:
a subgraph with omitted edges can only have smaller score at any weighting.
Here isolated vertices are kept in the common ambient vertex type. -/
theorem local_nonjump (h : ∀ m : ℕ, ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ α < lagrangian H ∧
    ∀ U : Finset (Fin n), U.card ≤ m → lagrangian (H.hypergraphInduce U) ≤ α) :
    ∀ β > α, ¬ HasDensityJump 3 α β true := by
  intro β hab hj
  obtain ⟨m,hm,hb⟩ := (large_order hab).exists
  obtain ⟨n,H,hu,ha,hU⟩ := h m
  have : Nonempty (Fin n) := by
    by_contra hn
    have hempty : H = H.hypergraphInduce ∅ := by
      ext e
      simp only [hypergraphInduce, mem_filter, iff_self_and]
      exact fun _ i _ => (hn ⟨i⟩).elim
    exact ha.not_ge (hempty.symm ▸ hU ∅ (by simp) : lagrangian H ≤ α)
  obtain ⟨w,hw,hmax,_⟩ := lagrangian_attained H
  obtain ⟨N,f,S,hS,hb'⟩ := jump_forces_subset hj hu hw (ha.trans_eq hmax) m
  refine hb'.not_ge (density_le_by_sampling (blow_uniform hu (separated_fiber f)) hm hS β ?_)
  intro T _ ht
  subst m
  apply le_of_mul_le_mul_left _ (corr_pos hm)
  rw [density_masses hu f hm, ← score_projected H f T]
  exact ((le_lagrangian (masses_weights f (by omega)) _).trans
    (hU _ card_image_le)).trans hb.le

/-- A more direct form of the criterion: a single witness with every
weighting bounded by `b < β` rules out the target `β`. -/
theorem no_jump_of_template {b : ℝ} (hb : b < β) (hu : H.IsUniform 3)
    {w : V → ℝ} (hw : w ∈ weights V) (ha : α < 6 * score H w)
    (hupper : ∀ x ∈ weights V, 6 * score H x ≤ b) :
    ¬ HasDensityJump 3 α β true := by
  classical
  intro hj
  obtain ⟨k,hk⟩ := eventually_atTop.mp (large_order hb)
  obtain ⟨n,f,S,hS,h⟩ := jump_forces_subset hj hu hw ha k
  obtain ⟨hs,hb'⟩ := hk _ hS
  have hh := mul_lt_mul_of_pos_left h (corr_pos hs)
  rw [density_masses hu f hs] at hh
  exact (hb'.trans hh).not_ge (hupper _ (masses_weights f (by omega)))

/-- Right accumulation of actual finite normalized Lagrangians suffices. -/
theorem nonjump_of_accumulation (h : ∀ β > α,
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : Finset (Finset V)),
      H.IsUniform 3 ∧ α < lagrangian H ∧ lagrangian H < β) :
    ∀ β > α, ¬ HasDensityJump 3 α β true := by
  intro β hab
  obtain ⟨V,inst,inh,H,hu,ha,hb⟩ := h β hab
  obtain ⟨w,hw,hm,_⟩ := lagrangian_attained H
  exact no_jump_of_template hb hu hw (ha.trans_eq hm) (fun _ hx => le_lagrangian hx H)

end Erdos837
