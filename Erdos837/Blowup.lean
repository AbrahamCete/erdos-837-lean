import Erdos837.Basic

/-! # Exact blow-up identities

One vertex is chosen in each part of an edge. Disjoint parts imply that
a lifted edge determines the original edge and each individual choice.
-/

noncomputable section
namespace Erdos837
open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def Separated (p : V → Finset W) : Prop :=
  ∀ ⦃i j : V⦄ ⦃x : W⦄, x ∈ p i → x ∈ p j → i = j

def pick (e : Finset V) (f : ∀ i, i ∈ e → W) : Finset W :=
  e.attach.image (fun i : ↥e ↦ f i i.property)

def lifts (p : V → Finset W) (e : Finset V) : Finset (Finset W) :=
  (e.pi p).image (pick e)

def blow (H : Finset (Finset V)) (p : V → Finset W) : Finset (Finset W) :=
  H.biUnion (lifts p)

variable {e : Finset V} {p : V → Finset W} {H : Finset (Finset V)}

omit [DecidableEq V] in
theorem mem_pick {f : ∀ i, i ∈ e → W} {x : W} :
    x ∈ pick e f ↔ ∃ i, ∃ h : i ∈ e, f i h = x := by
  simp [pick]

omit [DecidableEq W] in
theorem pick_injective (hp : Separated p) {f : ∀ i, i ∈ e → W} (hf : f ∈ e.pi p) :
    Function.Injective (fun i : ↥e ↦ f i i.property) := by
  intro i j h
  have hi := mem_pi.mp hf i i.property
  have hj := mem_pi.mp hf j j.property
  rw [show f i i.property = f j j.property from h] at hi
  exact Subtype.ext (hp hi hj)

theorem pick_injOn (hp : Separated p) : Set.InjOn (pick (W := W) e) (e.pi p : Set _) := by
  intro f hf g hg he
  funext i hi
  obtain ⟨j, hj, hj'⟩ := mem_pick.mp (show f i hi ∈ pick e g by
    rw [← he]; exact mem_pick.mpr ⟨i, hi, rfl⟩)
  have := mem_pi.mp hg j hj
  rw [hj'] at this
  have eq := hp this (mem_pi.mp hf i hi)
  subst j
  exact hj'.symm

theorem mem_source_iff (hp : Separated p) {s : Finset W} (hs : s ∈ lifts p e) (i : V) :
    i ∈ e ↔ ∃ x ∈ s, x ∈ p i := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
  constructor
  · intro hi
    exact ⟨f i hi, mem_pick.mpr ⟨i, hi, rfl⟩, mem_pi.mp hf i hi⟩
  · rintro ⟨x, hx, hi⟩
    obtain ⟨j, hj, rfl⟩ := mem_pick.mp hx
    rwa [hp hi (mem_pi.mp hf j hj)]

theorem blow_uniform {r : ℕ} (hH : H.IsUniform r) (hp : Separated p) :
    (blow H p).IsUniform r := by
  intro s hs
  obtain ⟨e, he, hs⟩ := mem_biUnion.mp hs
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
  rw [pick, card_image_of_injective _ (pick_injective hp hf), card_attach, hH e he]

theorem score_blow (H : Finset (Finset V)) (hp : Separated p) (x : W → ℝ) :
    score (blow H p) x = score H (fun i ↦ ∑ j ∈ p i, x j) := by
  have hd : (H : Set (Finset V)).PairwiseDisjoint (lifts p) := by
    intro e _ e' _ hne
    refine disjoint_left.mpr fun s hs hs' => hne ?_
    ext i
    exact (mem_source_iff hp hs i).trans (mem_source_iff hp hs' i).symm
  unfold score blow
  rw [sum_biUnion hd]
  refine sum_congr rfl fun e _ => ?_
  rw [lifts, sum_image (pick_injOn hp), prod_sum e p (fun _ j ↦ x j)]
  refine sum_congr rfl fun f hf => ?_
  rw [pick, prod_image (pick_injective hp hf).injOn]

theorem score_indicator (H : Finset (Finset V)) (S : Finset V) :
    score H (fun i ↦ if i ∈ S then 1 else 0) = (H.hypergraphInduce S).card := by
  rw [score, hypergraphInduce, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ⊆ S
  · simp [h, prod_eq_one (f := fun i ↦ if i ∈ S then (1 : ℝ) else 0)
      (s := e) (fun i hi => ite_eq_left (h hi))]
  · obtain ⟨i, hi, hni⟩ := not_subset.mp h
    rw [prod_eq_zero hi (ite_eq_right hni), ite_eq_right h, Nat.cast_zero]

theorem card_induced_blow (H : Finset (Finset V)) (hp : Separated p) (S : Finset W) :
    (((blow H p).hypergraphInduce S).card : ℝ) =
      score H (fun i ↦ ((p i ∩ S).card : ℝ)) := by
  rw [← score_indicator, score_blow H hp]
  congr 1
  funext i
  rw [← sum_filter, filter_mem_eq_inter]
  simp

/-- Every part of the partition is a fiber, possibly empty. -/
def fiber (f : W → V) [Fintype W] (i : V) : Finset W := univ.filter (f · = i)

omit [DecidableEq W] in
theorem separated_fiber [Fintype W] (f : W → V) : Separated (fiber f) := by
  intro i j x hi hj
  exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

theorem fiber_inter [Fintype W] (f : W → V) (S : Finset W) (i : V) :
    fiber f i ∩ S = S.filter (f · = i) := by
  ext; simp [fiber, and_comm]

theorem sum_fiber_card [Fintype V] [Fintype W] (f : W → V) (S : Finset W) :
    (∑ i, ((fiber f i ∩ S).card : ℝ)) = S.card := by
  simpa [fiber_inter] using sum_fiberwise S f (fun _ ↦ (1 : ℝ))

theorem prescribed_fibers [Fintype V] (r : V → ℕ) :
    ∃ f : Fin (∑ i, r i) → V, ∀ i, (fiber f i).card = r i := by
  classical
  let e : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  refine ⟨fun x ↦ (e.symm x).1, fun i => ?_⟩
  rw [fiber, card_filter, ← Equiv.sum_comp e]
  rw [Fintype.sum_sigma]
  simp

theorem card_blow [Fintype W] (H : Finset (Finset V)) (hp : Separated p) :
    ((blow H p).card : ℝ) = score H (fun i ↦ ((p i).card : ℝ)) := by
  simpa [hypergraphInduce] using card_induced_blow H hp univ

theorem univ_blow [Fintype W] (f : W → V) (H : Finset (Finset V)) (x : W → ℝ) :
    score (blow H (fiber f)) x = score H (fun i ↦ ∑ j with f j = i, x j) :=
  score_blow H (separated_fiber f) x

end Erdos837
