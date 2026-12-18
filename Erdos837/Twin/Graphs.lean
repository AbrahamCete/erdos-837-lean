import Erdos837.Split.Graft
import Erdos837.Twin.Outer

/-!
# Small outer graphs for the cycle chain and selector

The two right slots stand for the unsplit mark and the remaining old
vertices. As in the sparse chain, the listed triples include all edits.
-/

noncomputable section
namespace Erdos837.Twin
open Split (Vec left small edit)

set_option maxHeartbeats 2500000

def stepK (x : Vec 6) (c : ℝ) :=
  core (x 3) (x 4) (x 5) (x 1 + x 2) c

def stepX (x : Vec 6) := x 5
def stepV (x : Vec 6) := x 1 + x 2

theorem step_small : IsGraph (small stepK stepX stepV) := by
  apply (graph_triples (V := Fin 6 ⊕ Fin 2)
    [{.inl 3,.inl 4,.inl 1},
     {.inl 3,.inl 4,.inl 2},
     {.inl 3,.inl 4,.inl 0},
     {.inl 3,.inl 4,.inr 0},
     {.inl 3,.inl 4,.inr 1},
     {.inl 3,.inl 5,.inl 0},
     {.inl 3,.inl 5,.inr 0},
     {.inl 3,.inl 5,.inr 1},
     {.inl 4,.inl 5,.inl 1},
     {.inl 4,.inl 5,.inl 2},
     {.inl 5,.inl 1,.inr 0},
     {.inl 5,.inl 1,.inr 1},
     {.inl 5,.inl 2,.inl 0},
     {.inl 5,.inl 2,.inr 0},
     {.inl 5,.inl 2,.inr 1},
     {.inl 0,.inl 1,.inl 2},
     {.inl 0,.inl 1,.inr 0}] (by decide +kernel)).congr
  intro x
  simp [small, edit, stepK, stepX, stepV, core, left]
  ring

theorem step_zero : ∀ c, edit stepK stepX stepV
    (fun i ↦ if i = 0 then 1 else 0) 1 c = 0 := by
  intro c
  simp [edit, stepK, core]

def topK (x : Vec 7) (c : ℝ) :=
  outer (x 3) (x 4) (x 5) (x 6) (x 1 + x 2) c

def topX (x : Vec 7) := x 6
def topV (x : Vec 7) := x 1 + x 2

theorem top_small : IsGraph (small topK topX topV) := by
  apply (graph_triples (V := Fin 7 ⊕ Fin 2)
    [{.inl 6,.inl 3,.inl 5},
     {.inl 3,.inl 4,.inl 1},
     {.inl 3,.inl 4,.inl 2},
     {.inl 6,.inl 5,.inl 1},
     {.inl 6,.inl 5,.inl 2},
     {.inl 4,.inl 5,.inl 1},
     {.inl 4,.inl 5,.inl 2},
     {.inl 6,.inl 4,.inl 0},
     {.inl 6,.inl 4,.inr 0},
     {.inl 6,.inl 4,.inr 1},
     {.inl 3,.inl 4,.inl 0},
     {.inl 3,.inl 4,.inr 0},
     {.inl 3,.inl 4,.inr 1},
     {.inl 4,.inl 5,.inl 0},
     {.inl 4,.inl 5,.inr 0},
     {.inl 4,.inl 5,.inr 1},
     {.inl 6,.inl 1,.inr 0},
     {.inl 6,.inl 1,.inr 1},
     {.inl 6,.inl 2,.inl 0},
     {.inl 6,.inl 2,.inr 0},
     {.inl 6,.inl 2,.inr 1},
     {.inl 0,.inl 1,.inl 2},
     {.inl 0,.inl 1,.inr 0}] (by decide +kernel)).congr
  intro x
  simp [small, edit, topK, topX, topV, outer, left]
  ring

theorem top_zero : ∀ c, edit topK topX topV
    (fun i ↦ if i = 0 then 1 else 0) 1 c = 0 := by
  intro c
  simp [edit, topK, outer]

end Erdos837.Twin
