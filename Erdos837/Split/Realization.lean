import Erdos837.Split.Graft
import Erdos837.Split.Selector

/-!
# Realization of the sparse chain and selector

The two small edge lists already include the deletions and insertions.
The right slots in each list are the mark and the remaining old vertices.
-/

noncomputable section
namespace Erdos837.Split
open Finset

set_option maxHeartbeats 2500000

def stepK (x : Vec 6) (c : ℝ) :=
  x 3 * c * (x 5 + (x 1 + x 2 + x 4)) + x 5 * (x 1 + x 2) * x 4

def stepX (x : Vec 6) := x 3
def stepV (x : Vec 6) := x 1 + x 2 + x 4

theorem step_small : IsGraph (small stepK stepX stepV) := by
  apply (graph_triples (V := Fin 6 ⊕ Fin 2)
    [{.inl 3,.inl 1,.inr 0},
     {.inl 3,.inl 1,.inr 1},
     {.inl 3,.inl 2,.inl 0},
     {.inl 3,.inl 2,.inr 0},
     {.inl 3,.inl 2,.inr 1},
     {.inl 3,.inl 4,.inl 0},
     {.inl 3,.inl 4,.inr 0},
     {.inl 3,.inl 4,.inr 1},
     {.inl 3,.inl 5,.inl 0},
     {.inl 3,.inl 5,.inr 0},
     {.inl 3,.inl 5,.inr 1},
     {.inl 1,.inl 4,.inl 5},
     {.inl 2,.inl 4,.inl 5},
     {.inl 0,.inl 1,.inl 2},
     {.inl 0,.inl 1,.inl 4},
     {.inl 0,.inl 1,.inr 0}] (by decide +kernel)).congr
  intro x
  simp [small, edit, stepK, stepX, stepV, left]
  ring

theorem step_zero : ∀ c, edit stepK stepX stepV
    (fun i ↦ if i = 0 then 1 else 0) 1 c = 0 := by
  intro c
  simp [edit, stepK, stepX]

def collapse (x : Vec 9) (c : ℝ) : Vec 8 :=
  ![x 3, c, x 4, x 5, x 6, x 1 + x 2, x 7, x 8]

def topK (x : Vec 9) (c : ℝ) := outer (collapse x c)
def topX (x : Vec 9) := x 3 + x 7
def topV (x : Vec 9) := x 4 + (x 1 + x 2)

theorem top_small : IsGraph (small topK topX topV) := by
  apply (graph_triples (V := Fin 9 ⊕ Fin 2)
    [{.inl 3,.inl 0,.inl 2},
     {.inl 3,.inr 0,.inl 1},
     {.inl 3,.inr 0,.inl 2},
     {.inl 3,.inr 1,.inl 1},
     {.inl 3,.inr 1,.inl 2},
     {.inl 4,.inl 5,.inl 1},
     {.inl 4,.inl 5,.inl 2},
     {.inl 5,.inl 6,.inl 1},
     {.inl 5,.inl 6,.inl 2},
     {.inl 3,.inl 4,.inl 7},
     {.inl 0,.inl 4,.inl 7},
     {.inr 0,.inl 4,.inl 7},
     {.inr 1,.inl 4,.inl 7},
     {.inl 3,.inl 6,.inl 7},
     {.inl 5,.inl 6,.inl 7},
     {.inl 0,.inl 2,.inl 7},
     {.inr 0,.inl 1,.inl 7},
     {.inr 0,.inl 2,.inl 7},
     {.inr 1,.inl 1,.inl 7},
     {.inr 1,.inl 2,.inl 7},
     {.inl 3,.inl 5,.inl 8},
     {.inl 0,.inl 5,.inl 8},
     {.inr 0,.inl 5,.inl 8},
     {.inr 1,.inl 5,.inl 8},
     {.inl 0,.inl 6,.inl 8},
     {.inr 0,.inl 6,.inl 8},
     {.inr 1,.inl 6,.inl 8},
     {.inl 4,.inl 6,.inl 8},
     {.inl 3,.inl 1,.inl 8},
     {.inl 3,.inl 2,.inl 8},
     {.inl 6,.inl 1,.inl 8},
     {.inl 6,.inl 2,.inl 8},
     {.inl 4,.inl 7,.inl 8},
     {.inl 5,.inl 7,.inl 8},
     {.inl 1,.inl 7,.inl 8},
     {.inl 2,.inl 7,.inl 8},
     {.inl 0,.inl 1,.inl 2},
     {.inl 0,.inl 1,.inl 4},
     {.inl 0,.inl 1,.inr 0}] (by decide +kernel)).congr
  intro x
  simp [small, edit, topK, topX, topV, outer, collapse, left]
  ring

theorem top_zero : ∀ c, edit topK topX topV
    (fun i ↦ if i = 0 then 1 else 0) 1 c = 0 := by
  intro c
  simp [edit, topK, outer, collapse]

end Erdos837.Split
