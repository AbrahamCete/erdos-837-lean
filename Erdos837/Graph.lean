import Erdos837.Criterion

/-!
# Realizing polynomials as simple 3-graphs

The rules below preserve equality of polynomials for **all** real inputs,
not just probability vectors. In particular no multiplicity or repeated
vertex is introduced by an optimization on a collapsed graph.
-/

noncomputable section
namespace Erdos837
open Finset

variable {V W : Type} {P Q : (V → ℝ) → ℝ}

/-- The polynomial is exactly the score of a finite, simple, uniform 3-graph. -/
def IsGraph (P : (V → ℝ) → ℝ) : Prop :=
  ∃ H : Finset (Finset V), H.IsUniform 3 ∧ ∀ x, score H x = P x

theorem IsGraph.congr (hp : IsGraph P) (h : ∀ x, P x = Q x) : IsGraph Q :=
  (funext h : P = Q) ▸ hp

theorem IsGraph.scale (hp : IsGraph P) (a : ℝ) (w : V → ℝ) :
    P (fun i ↦ a * w i) = a^3 * P w := by
  obtain ⟨H, hu, he⟩ := hp
  rw [← he, ← he, score_scale hu]

theorem IsGraph.zero (hp : IsGraph P) : P (fun _ ↦ 0) = 0 := by
  simpa using hp.scale 0 (fun _ ↦ 0)

theorem IsGraph.lift [DecidableEq V] [DecidableEq W] (hp : IsGraph P)
    {p : V → Finset W} (h : Separated p) :
    IsGraph (fun x ↦ P fun i ↦ ∑ j ∈ p i, x j) := by
  obtain ⟨H, hu, he⟩ := hp
  exact ⟨blow H p, blow_uniform hu h, fun x => (score_blow H h x).trans (he _)⟩

theorem IsGraph.rename (hp : IsGraph P) {f : V → W} (h : Function.Injective f) :
    IsGraph (fun x ↦ P (fun i ↦ x (f i))) := by
  classical
  have hs : Separated (fun i ↦ {f i}) := by
    intro i j k hi hj
    exact h ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))
  simpa using hp.lift hs

/-- An induced subgraph containing every edge of one summand and no edges
of the other is a witness that their union has no double counting. -/
theorem IsGraph.join [DecidableEq V] (hp : IsGraph P) (hq : IsGraph Q) (S : Finset V)
    (h₁ : P (fun i ↦ if i ∈ S then 1 else 0) = P (fun _ ↦ 1))
    (h₂ : Q (fun i ↦ if i ∈ S then 1 else 0) = 0) :
    IsGraph (fun x ↦ P x + Q x) := by
  obtain ⟨H, hu, he⟩ := hp
  obtain ⟨K, ku, ke⟩ := hq
  have heq : H.hypergraphInduce S = H := by
    rw [← he, ← he, score_indicator] at h₁
    have hc : #(H.hypergraphInduce S) = #H := by
      apply (Nat.cast_inj (R := ℝ)).mp
      simpa [score] using h₁
    exact eq_of_subset_of_card_le (filter_subset _ _) hc.ge
  have keq : K.hypergraphInduce S = ∅ := by
    rw [← ke, score_indicator] at h₂
    exact card_eq_zero.mp (Nat.cast_eq_zero.mp h₂)
  have hd : Disjoint H K := by
    refine disjoint_left.mpr fun e h k => ?_
    have heS : e ⊆ S := (mem_filter.mp (heq.symm ▸ h : e ∈ H.hypergraphInduce S)).2
    exact notMem_empty e (keq ▸ (mem_filter.mpr ⟨k, heS⟩ : e ∈ K.hypergraphInduce S))
  refine ⟨H ∪ K, fun e h => (mem_union.mp h).elim (hu e) (ku e), fun x => ?_⟩
  dsimp only
  rw [← he, ← ke, score, sum_union hd]
  rfl

theorem IsGraph.combine [Fintype V] [Fintype W] {R : (W → ℝ) → ℝ}
    (hp : IsGraph P) (hr : IsGraph R) :
    IsGraph (fun x : V ⊕ W → ℝ ↦ P (fun i ↦ x (.inl i)) + R (fun j ↦ x (.inr j))) := by
  classical
  apply (hp.rename Sum.inl_injective).join (hr.rename Sum.inr_injective)
    (univ.image (Sum.inl : V → V ⊕ W))
  · simp
  · simpa using hr.zero

theorem graph_triples [DecidableEq V] (L : List (Finset V))
    (h : L.Nodup ∧ ∀ e ∈ L, e.card = 3) :
    IsGraph (fun x ↦ (L.map fun e ↦ ∏ i ∈ e, x i).sum) :=
  ⟨L.toFinset, fun e he => h.2 e (List.mem_toFinset.mp he),
    fun _ => List.sum_toFinset _ h.1⟩

/-- Normalization with a freely chosen fallback when the entire part has mass zero. -/
theorem normalize [Fintype V] [Nonempty V] {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ v ∈ weights V, ∀ i, w i = (∑ j, w j) * v i := by
  have hn : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => hw j
  rcases hn.eq_or_lt with h | h
  · obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨v,hv⟩ := weights_nonempty i
    refine ⟨v,hv,fun j => ?_⟩
    rw [← h, zero_mul]
    exact le_antisymm ((single_le_sum (f := w) (fun k _ => hw k) (mem_univ j)).trans_eq h.symm) (hw j)
  · refine ⟨fun i ↦ w i / ∑ j, w j, ⟨fun i => div_nonneg (hw i) hn, ?_⟩, fun i => ?_⟩
    · simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ h.ne']
    · exact (mul_div_cancel₀ _ h.ne').symm

theorem IsGraph.homogeneous_bound [Fintype V] [Nonempty V] (hp : IsGraph P)
    {b : ℝ} (h : ∀ w ∈ weights V, P w ≤ b) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    P w ≤ b * (∑ j, w j)^3 := by
  obtain ⟨v, hv, he⟩ := normalize hw
  calc
    P w = P (fun i ↦ (∑ j, w j) * v i) := congrArg P (funext he)
    _ = (∑ j, w j)^3 * P v := hp.scale _ _
    _ ≤ _ := by
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (h _ hv)
        (pow_nonneg (sum_nonneg fun i _ => hw i) _)

theorem graph_empty : IsGraph (fun _ : V → ℝ ↦ 0) :=
  ⟨∅, by simp [IsUniform], by simp [score]⟩

theorem graph_product : IsGraph (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) := by
  apply (graph_triples [({0,1,2} : Finset (Fin 3))] (by decide +kernel)).congr
  intro x
  simp
  ring

variable {U : Type} [Fintype V] [Fintype W] [Fintype U]

/-- Three disjoint vertex classes, with every transversal edge. -/
theorem graph_transversal : IsGraph (fun w : V ⊕ W ⊕ U → ℝ ↦
    (∑ i, w (.inl i)) * (∑ j, w (.inr (.inl j))) * (∑ k, w (.inr (.inr k)))) := by
  classical
  let a : V → V ⊕ W ⊕ U := Sum.inl
  let b : W → V ⊕ W ⊕ U := fun i ↦ .inr (.inl i)
  let c : U → V ⊕ W ⊕ U := fun i ↦ .inr (.inr i)
  let p : Fin 3 → Finset (V ⊕ W ⊕ U) := ![univ.image a, univ.image b, univ.image c]
  have h : Separated p := by
    intro i j x hi hj
    fin_cases i <;> fin_cases j <;> cases x with
    | inl v => simp [p,a,b,c] at *
    | inr z => cases z <;> simp [p,a,b,c] at *
  apply (graph_product.lift h).congr
  intro w
  have ha : Function.Injective a := Sum.inl_injective
  have hb : Function.Injective b := Sum.inr_injective.comp Sum.inl_injective
  have hc : Function.Injective c := Sum.inr_injective.comp Sum.inr_injective
  change (∑ i ∈ univ.image a, w i) * (∑ i ∈ univ.image b, w i) *
    (∑ i ∈ univ.image c, w i) = _
  rw [sum_image ha.injOn, sum_image hb.injOn, sum_image hc.injOn]

/-- Fill the last two classes of a transversal graph with independent graphs. -/
theorem IsGraph.transversal {R : (W → ℝ) → ℝ} {T : (U → ℝ) → ℝ}
    (hr : IsGraph R) (ht : IsGraph T) :
    IsGraph (fun w : V ⊕ W ⊕ U → ℝ ↦
      R (fun j ↦ w (.inr (.inl j))) + T (fun k ↦ w (.inr (.inr k))) +
      (∑ i, w (.inl i)) * (∑ j, w (.inr (.inl j))) * (∑ k, w (.inr (.inr k)))) := by
  classical
  apply ((hr.combine ht).rename Sum.inr_injective).join graph_transversal
    (univ.image (Sum.inr : W ⊕ U → V ⊕ W ⊕ U))
  · simp
  · simp

end Erdos837
