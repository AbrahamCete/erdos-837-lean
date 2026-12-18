import Erdos837.Split.Terminal

/-!
# Cloning a mark and making the split-edge edit

Coordinates 0, 1, 2 in the new part stand for A′, S₁, S₂. In the small
outer graph the two right coordinates stand for the original mark Y and
the rest of the child. Thus the size of the outer certificate is independent
of the chain length. Both directions of the weight correspondence are needed.
-/

noncomputable section
namespace Erdos837.Split
open Finset

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

def left (w : Fin n ⊕ T → ℝ) : Vec n := fun i ↦ w (.inl i)

def merge (m : T) (w : Fin n ⊕ T → ℝ) : T → ℝ :=
  fun i ↦ w (.inr i) + if i = m then w (.inl 0) else 0

def mass (w : Fin n ⊕ T → ℝ) : ℝ := (∑ i, w (.inr i)) + w (.inl 0)

theorem sum_merge (m : T) (w : Fin n ⊕ T → ℝ) : ∑ i, merge m w i = mass w := by
  simp [merge, mass, sum_add_distrib]

/-- The extra contribution outside the inherited edges. -/
def edit (K : Vec n → ℝ → ℝ) (X V : Vec n → ℝ) (x : Vec n) (y c : ℝ) : ℝ :=
  K x c + x 0 * x 1 * (V x - X x + y - x 1)

def small (K : Vec n → ℝ → ℝ) (X V : Vec n → ℝ) (w : Fin n ⊕ Fin 2 → ℝ) : ℝ :=
  edit K X V (left w) (w (.inr 0)) (w (.inr 0) + w (.inr 1) + w (.inl 0))

def graft (m : T) (P : (T → ℝ) → ℝ) (K : Vec n → ℝ → ℝ) (X V : Vec n → ℝ)
    (w : Fin n ⊕ T → ℝ) : ℝ :=
  P (merge m w) + edit K X V (left w) (w (.inr m)) (mass w)

private def groups (m : T) : Fin n ⊕ Fin 2 → Finset (Fin n ⊕ T)
  | .inl j => {.inl j}
  | .inr i => if i = 0 then {.inr m} else (univ.erase m).image Sum.inr

omit [NeZero n] in
private theorem separated_groups (m : T) : Separated (groups (n := n) m) := by
  rintro (i | i) (j | j) x hi hj
  · exact congrArg Sum.inl (Sum.inl.inj ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)))
  · cases x <;> fin_cases j <;> simp [groups] at *
  · cases x <;> fin_cases i <;> simp [groups] at *
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals cases x <;> simp [groups] at *; grind

private theorem edit_graph (m : T) {K : Vec n → ℝ → ℝ} {X V : Vec n → ℝ}
    (hk : IsGraph (small K X V)) :
    IsGraph (fun w : Fin n ⊕ T → ℝ ↦ edit K X V (left w) (w (.inr m)) (mass w)) := by
  apply (hk.lift (separated_groups m)).congr
  intro w
  have he : ∑ j ∈ (univ.erase m).image (Sum.inr : T → Fin n ⊕ T), w j =
      ∑ i ∈ univ.erase m, w (.inr i) := sum_image Sum.inr_injective.injOn
  unfold small left
  simp [groups, he, mass, add_comm (w (.inr m))]

omit [Fintype T] in
private theorem clone_graph (m : T) {P : (T → ℝ) → ℝ} (hp : IsGraph P) :
    IsGraph (fun w : Fin n ⊕ T → ℝ ↦ P (merge m w)) := by
  let p : T → Finset (Fin n ⊕ T) := fun i ↦ insert (.inr i) (if i = m then {.inl 0} else ∅)
  have hs : Separated p := by
    intro i j x hi hj
    cases x <;> by_cases h : i = m <;> by_cases h' : j = m <;>
      simp [p, h, h'] at hi hj ⊢ <;> grind
  apply (hp.lift hs).congr
  intro w
  apply congrArg P
  funext i
  by_cases h : i = m <;> simp [p, h, merge]

theorem graft_graph (m : T) {P : (T → ℝ) → ℝ} (hp : IsGraph P)
    {K : Vec n → ℝ → ℝ} {X V : Vec n → ℝ} (hk : IsGraph (small K X V))
    (hzero : ∀ c, edit K X V (fun i ↦ if i = 0 then 1 else 0) 1 c = 0) :
    IsGraph (graft m P K X V) := by
  apply (clone_graph m hp).join (edit_graph m hk)
    (insert (.inl 0) (univ.image (Sum.inr : T → Fin n ⊕ T)))
  · unfold merge
    simp
  · unfold left
    simp [hzero]

omit [DecidableEq T] [NeZero n] in
theorem left_nonneg {w : Fin n ⊕ T → ℝ} (hw : w ∈ weights _) (i : Fin n) :
    0 ≤ left w i := hw.1 _

omit [DecidableEq T] in
theorem mass_nonneg {w : Fin n ⊕ T → ℝ} (hw : w ∈ weights _) :
    0 ≤ mass w := add_nonneg (sum_nonneg fun _ _ => hw.1 _) (hw.1 _)

omit [DecidableEq T] in
theorem weight_parts {w : Fin n ⊕ T → ℝ} :
    (∑ i, w i) = (∑ i, left w i) - left w 0 + mass w := by
  unfold left mass
  rw [Fintype.sum_sum_type]
  ring

variable {m : T} {P : (T → ℝ) → ℝ}

/-- Extract a child point and two normalized split parameters. If the
child class is empty, the choice of its profile point is immaterial. -/
theorem decompose (m : T) (hp : IsGraph P) {w : Fin n ⊕ T → ℝ} (hw : w ∈ weights _) :
    ∃ d p r b : ℝ, profile m P d p ∧ 0 ≤ r ∧ r ≤ d ∧ 0 ≤ b ∧
      mass w * b ≤ left w 1 + left w 2 ∧
      ∀ K X V, graft m P K X V w =
        K (left w) (mass w) + gain d p r b (X (left w)) (V (left w)) (mass w) := by
  let : Nonempty T := ⟨m⟩
  have hn : ∀ i, 0 ≤ merge m w i := by
    intro i
    apply add_nonneg (hw.1 _)
    split
    · exact hw.1 _
    · exact le_rfl
  obtain ⟨u,hu,he⟩ := normalize hn
  simp only [sum_merge] at he
  have hP : P (merge m w) = mass w ^ 3 * P u :=
    (congrArg P (funext he)).trans (hp.scale _ _)
  have heq : w (.inr m) + left w 0 = mass w * u m := by simpa [merge, left] using he m
  have h₀ := left_nonneg hw 0
  have h₁ := left_nonneg hw 1
  have h₂ := left_nonneg hw 2
  have hy := hw.1 (.inr m)
  rcases (mass_nonneg hw).eq_or_lt with hc | hc
  · have hz : left w 0 = 0 := by rw [← hc] at heq; linarith
    refine ⟨u m, P u, 0, 0, ⟨u,hu,rfl,rfl⟩, le_rfl, hu.1 m, le_rfl, by linarith, ?_⟩
    intro K X V
    simp [graft, edit, hP, gain, ← hc, hz]
  · let r := left w 0 / mass w
    let b := left w 1 / mass w
    have hr : r ≤ u m := (div_le_iff₀ hc).mpr (by linarith)
    have er : left w 0 = mass w * r := (mul_div_cancel₀ _ hc.ne').symm
    have eb : left w 1 = mass w * b := (mul_div_cancel₀ _ hc.ne').symm
    refine ⟨u m, P u, r, b, ⟨u,hu,rfl,rfl⟩, div_nonneg h₀ hc.le, hr,
      div_nonneg h₁ hc.le, by linarith, ?_⟩
    intro K X V
    have ey : w (.inr m) = mass w * u m - mass w * r := by linarith
    unfold graft edit gain
    rw [hP, er, eb, ey]
    ring

/-- Independently prescribe both splits while leaving all merged coordinates
unchanged. This is the converse of the upper-bound relaxation. -/
theorem compose (hp : IsGraph P) {d p r b c : ℝ} (h : profile m P d p)
    (hc : 0 ≤ c) (hr : r ≤ d) {x : Vec n} (hx : ∀ i, 0 ≤ x i)
    (hs : (∑ i, x i) - x 0 + c = 1) (ha : x 0 = c*r) (hb : x 1 = c*b) :
    ∃ w ∈ weights (Fin n ⊕ T), left w = x ∧
      ∀ K X V, graft m P K X V w = K x c + gain d p r b (X x) (V x) c := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  let w : Fin n ⊕ T → ℝ := Sum.elim x (fun i ↦ c*u i - if i=m then x 0 else 0)
  have hm : merge m w = fun i ↦ c * u i := by
    funext i
    simp [merge,w]
  have hw : mass w = c := by
    rw [← sum_merge m, hm, ← mul_sum, hu.2, mul_one]
  have hl : left w = x := rfl
  refine ⟨w, ⟨?_, ?_⟩, hl, ?_⟩
  · rintro (i | i)
    · exact hx i
    · change 0 ≤ c*u i - if i = m then x 0 else 0
      split
      · subst i
        rw [ha]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hr hc)
      · rw [sub_zero]
        exact mul_nonneg hc (hu.1 i)
  · rw [weight_parts, hl, hw, hs]
  · intro K X V
    have hy : w (.inr m) = c*u m - c*r := by simp [w,ha]
    unfold graft edit gain
    rw [hm, hp.scale, hw, hl, ha, hb, hy]
    ring

end Erdos837.Split
