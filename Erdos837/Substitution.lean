import Erdos837.Values

/-!
# Substitution into vertices

The vertices of a substitution form a dependent sum, with one finite
graph per slot. The exact optimization formula follows by normalizing each
part independently. The conditional form also records all slot masses.
-/

noncomputable section
namespace Erdos837
open Finset

structure Piece where
  V : Type
  finite : Fintype V
  inhabited : Nonempty V
  P : (V → ℝ) → ℝ
  graph : IsGraph P
  value : ℝ
  upper : ∀ w ∈ weights V, P w ≤ value
  lower : ∃ w ∈ weights V, P w = value

attribute [instance] Piece.finite Piece.inhabited

def emptyPiece : Piece where
  V := Unit
  finite := inferInstance
  inhabited := inferInstance
  P := fun _ ↦ 0
  graph := graph_empty
  value := 0
  upper _ _ := le_rfl
  lower := ⟨fun _ ↦ 1, ⟨by simp,by simp⟩,rfl⟩

theorem IsValue.piece {a : ℝ} (h : IsValue a) : ∃ B : Piece, B.value = a := by
  obtain ⟨V,f,n,H,hu,hl⟩ := h
  obtain ⟨w,hw,he,hm⟩ := lagrangian_attained H
  refine ⟨⟨V,f,n,score H,⟨H,hu,fun _ => rfl⟩,a,fun v hv => ?_,⟨w,hw,?_⟩⟩,rfl⟩
  · linarith [hm v hv]
  · linarith

variable {V : Type} {P : (V → ℝ) → ℝ}

theorem IsGraph.singleton (hp : IsGraph P) (i : V) {w : V → ℝ}
    (h : ∀ j, j ≠ i → w j = 0) : P w = 0 := by
  classical
  obtain ⟨H,hu,he⟩ := hp
  rw [← he,score]
  refine sum_eq_zero fun e he => ?_
  have hn : ¬e ⊆ {i} := by
    intro hs
    have := card_le_card hs
    rw [hu e he,card_singleton] at this
    omega
  obtain ⟨j,hj,hji⟩ := not_subset.mp hn
  exact prod_eq_zero hj (h j (fun h => hji (mem_singleton.mpr h)))

variable [Fintype V] (B : V → Piece)

abbrev Parts := (i : V) × (B i).V

def partMass (w : Parts B → ℝ) (i : V) := ∑ j, w ⟨i,j⟩

def substitute (P : (V → ℝ) → ℝ) (w : Parts B → ℝ) :=
  P (partMass B w) + ∑ i, (B i).P (fun j ↦ w ⟨i,j⟩)

def decorated (P : (V → ℝ) → ℝ) (b : V → ℝ) (x : V → ℝ) :=
  P x + ∑ i, b i * (x i)^3

theorem substitution_graph (hp : IsGraph P) : IsGraph (substitute B P) := by
  classical
  suffices hh : ∀ S : Finset V, IsGraph (fun w : Parts B → ℝ ↦
      P (partMass B w) + ∑ i ∈ S, (B i).P (fun j ↦ w ⟨i,j⟩)) from hh univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    let p : V → Finset (Parts B) := fun i ↦ univ.image (Sigma.mk i)
    have h : Separated p := by
      intro i j w hi hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,he⟩ := mem_image.mp hj
      exact (Sigma.mk.inj he).1.symm
    apply (hp.lift h).congr
    intro w
    simp [p, sum_image sigma_mk_injective.injOn]
    rfl
  | @insert i S hi ih =>
    have h := (B i).graph.rename
      (sigma_mk_injective (β := fun j ↦ (B j).V) (i := i))
    let A : Finset (Parts B) := univ.filter (fun y ↦ y.1 = i)
    have h₁ : (B i).P (fun j ↦ if (⟨i,j⟩ : Parts B) ∈ A then 1 else 0) =
        (B i).P (fun _ ↦ 1) := by simp [A]
    have h₂ : (fun w : Parts B → ℝ ↦
        P (partMass B w) + ∑ k ∈ S, (B k).P (fun j ↦ w ⟨k,j⟩))
          (fun y ↦ if y ∈ A then 1 else 0) = 0 := by
      dsimp only
      rw [hp.singleton i,zero_add]
      · refine sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := by rintro rfl; contradiction
        simpa [A,hji] using (B j).graph.zero
      · intro j hj
        simp [partMass,A,hj]
    apply (h.join ih A h₁ h₂).congr
    intro w
    rw [sum_insert hi]
    ring

theorem partMass_weights {w : Parts B → ℝ} (hw : w ∈ weights _) :
    partMass B w ∈ weights V := by
  refine ⟨fun i => sum_nonneg fun j _ => hw.1 _, ?_⟩
  exact (Fintype.sum_sigma w).symm.trans hw.2

theorem substitute_upper (P : (V → ℝ) → ℝ) {w : Parts B → ℝ} (hw : w ∈ weights _) :
    substitute B P w ≤ decorated P (fun i ↦ (B i).value) (partMass B w) := by
  apply add_le_add_right
  exact sum_le_sum fun i _ =>
    (B i).graph.homogeneous_bound (B i).upper (fun j => hw.1 ⟨i,j⟩)

theorem substitute_attain (P : (V → ℝ) → ℝ) {x : V → ℝ} (hx : x ∈ weights V) :
    ∃ w ∈ weights (Parts B), partMass B w = x ∧
      substitute B P w = decorated P (fun i ↦ (B i).value) x := by
  choose v hv he using fun i => (B i).lower
  let w : Parts B → ℝ := fun y ↦ x y.1 * v y.1 y.2
  have hm : partMass B w = x := by
    funext i
    exact (mul_sum (univ : Finset (B i).V) (v i) (x i)).symm.trans
      (by rw [(hv i).2,mul_one])
  refine ⟨w,⟨fun y => mul_nonneg (hx.1 y.1) ((hv y.1).1 _),?_⟩,hm,?_⟩
  · rw [Fintype.sum_sigma]
    change ∑ i, partMass B w i = 1
    rw [hm,hx.2]
  · unfold substitute decorated
    rw [hm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    exact ((B i).graph.scale (x i) (v i)).trans (by rw [he i,mul_comm])

/-- Optimization after substitution, stated for an arbitrary description of
the decorated score image. -/
theorem decoration_value [Nonempty V] (hp : IsGraph P) {b : V → ℝ}
    (hb : ∀ i, IsValue (b i)) {S : Set ℝ}
    (hs : ∀ y, y ∈ S ↔ ∃ x ∈ weights V, decorated P b x = y) :
    IsValue (sSup S) ∧ IsGreatest S (sSup S) := by
  choose A ha using fun i => (hb i).piece
  have hb' : (fun i ↦ (A i).value) = b := funext ha
  have : Nonempty (Parts A) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨j⟩ := (A i).inhabited
    exact ⟨⟨i,j⟩⟩
  obtain ⟨H,hu,he⟩ := substitution_graph A hp
  obtain ⟨w,hw,hl,hm⟩ := lagrangian_attained H
  have hmax : IsGreatest S (decorated P b (partMass A w)) := by
    refine ⟨(hs _).mpr ⟨_,partMass_weights A hw,rfl⟩, fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (hs _).mp hy
    obtain ⟨u,hw',_,he'⟩ := substitute_attain A P hx
    have hu' := substitute_upper A P hw
    rw [hb'] at he' hu'
    linarith only [hm u hw',he u,he w,he',hu']
  obtain ⟨u,hw',_,he'⟩ := substitute_attain A P (partMass_weights A hw)
  have hu' := substitute_upper A P hw
  rw [hb'] at he' hu'
  rw [hmax.csSup_eq]
  exact ⟨⟨_,inferInstance,inferInstance,H,hu,by
    linarith only [hl, hm u hw',he u,he w,he',hu']⟩,hmax⟩

theorem zero_value : IsValue 0 := by
  let H : Finset (Finset Unit) := ∅
  obtain ⟨w,_,he,_⟩ := lagrangian_attained H
  exact ⟨Unit,inferInstance,inferInstance,H,by simp [H,IsUniform],by simpa [H,score] using he⟩

end Erdos837
