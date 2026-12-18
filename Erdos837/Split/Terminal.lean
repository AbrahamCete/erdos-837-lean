import Erdos837.Graph
import Erdos837.Split.ArmABound
import Erdos837.Split.ArmBBound
import Erdos837.Split.Chain

/-! # A marked graph at the bottom of the split-edge chain -/

noncomputable section
namespace Erdos837.Split
open Finset

set_option maxHeartbeats 1500000

theorem armA_graph : IsGraph armA := by
  apply (graph_triples (V := Fin 8)
    [{0,2,3},
     {0,1,4},
     {0,2,4},
     {1,3,4},
     {0,3,5},
     {1,3,5},
     {2,3,6},
     {1,5,6},
     {2,5,6},
     {4,5,6},
     {1,2,7},
     {2,4,7},
     {3,4,7},
     {0,5,7},
     {4,5,7},
     {0,6,7},
     {1,6,7},
     {3,6,7}] (by decide +kernel)).congr
  intro x
  simp [armA]
  ring

theorem armB_graph : IsGraph armB := by
  apply (graph_triples (V := Fin 7)
    [{0,1,3},
     {1,2,3},
     {1,2,4},
     {0,3,4},
     {0,2,5},
     {1,4,5},
     {3,4,5},
     {2,3,6},
     {0,4,6},
     {2,4,6},
     {0,5,6},
     {1,5,6},
     {3,5,6}] (by decide +kernel)).congr
  intro x
  simp [armB]
  ring

/-- The two-coordinate image records the marked weight and the raw score. -/
def profile {T : Type} [Fintype T] (m : T) (P : (T → ℝ) → ℝ) : Family :=
  fun d p ↦ ∃ w ∈ weights T, w m = d ∧ P w = p

def Realizes (G : Family) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (m : T) (P : (T → ℝ) → ℝ),
    IsGraph P ∧ G = profile m P

abbrev Ground := Unit ⊕ Fin 8 ⊕ Fin 7

def baseScore (w : Ground → ℝ) : ℝ :=
  armA (fun j ↦ w (.inr (.inl j))) + armB (fun k ↦ w (.inr (.inr k))) +
  w (.inl ()) * (∑ j, w (.inr (.inl j))) * (∑ k, w (.inr (.inr k)))

theorem base_graph : IsGraph baseScore := by
  apply (armA_graph.transversal (V := Unit) armB_graph).congr
  intro w
  simp [baseScore]

def seed : Family := profile (.inl ()) baseScore

theorem seed_graph : Realizes seed := ⟨Ground, inferInstance, .inl (), _, base_graph, rfl⟩

/-- Rational trial at the root of the two arms. -/
def seedPoint : Ground → ℝ
  | .inl _ => 0.3081
  | .inr (.inl i) => 0.34359754 * ![0.037131826953,0.127327111149,0.039748585098,
      0.143089355857,0.152299384840,0.149092256838,0.162900093728,0.188411385537] i
  | .inr (.inr i) => 0.34830246 * ![0.169237697391,0.036914844465,0.029151252222,
      0.179018323321,0.157347494389,0.217378600805,0.210951787407] i

theorem seed_terminal : Terminal seed where
  bound := by
    rintro d p ⟨w, hw, rfl, rfl⟩
    have h := hw.2
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at h
    let a := fun i : Fin 8 ↦ w (.inr (.inl i))
    let b := fun i : Fin 7 ↦ w (.inr (.inr i))
    have ha : ∀ i, 0 ≤ a i := fun i => hw.1 _
    have hb : ∀ i, 0 ≤ b i := fun i => hw.1 _
    apply terminal_bound (hw.1 _) (sum_nonneg (s := univ) (fun i _ => ha i))
      (sum_nonneg (s := univ) (fun i _ => hb i)) (by rw [add_assoc]; exact h)
    unfold baseScore
    linarith only [armA_graph.homogeneous_bound (fun _ hz => armA_bound hz) ha,
      armB_graph.homogeneous_bound (fun _ hz => armB_bound hz) hb]
  trial := by
    refine ⟨baseScore seedPoint, ⟨seedPoint, ⟨?_, ?_⟩, rfl, rfl⟩, ?_⟩
    · rintro (_ | (i | j))
      · norm_num [seedPoint]
      · fin_cases i <;> norm_num [seedPoint]
      · fin_cases j <;> norm_num [seedPoint]
    · norm_num [Fintype.sum_sum_type, Fin.sum_univ_eight, Fin.sum_univ_seven, seedPoint]
    · norm_num [baseScore, armA, armB, Fin.sum_univ_eight, Fin.sum_univ_seven, seedPoint]

end Erdos837.Split
