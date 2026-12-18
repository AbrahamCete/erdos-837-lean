import Erdos837.Twin.Digits

/-!
# The seven-slot binary operation

The first two slots are the children. Slot three contains the seed graph.
The restricted set is used to measure changes in each input separately.
-/

noncomputable section
namespace Erdos837.Intervals
open Split (Vec)

def P₀ : ℝ := 0.0405174136
def P₁ : ℝ := 0.0405174140
def Box := Set.Icc P₀ P₁
def Seeds := Set.Icc Twin.A₀ Twin.A₁

structure Slots (x y z u v a b : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  zn : 0 ≤ z
  un : 0 ≤ u
  vn : 0 ≤ v
  an : 0 ≤ a
  bn : 0 ≤ b
  total : x+y+z+u+v+a+b = 1

def core (x y z u v a b : ℝ) :=
  x*y*v + x*z*v + x*y*a + y*u*a + z*v*a + u*v*a + y*z*b +
    x*u*b + z*u*b + y*v*b + u*v*b + x*a*b + z*a*b

def poly (w : Vec 7) := core (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)

/-- Score as a function of seed, left child, right child, and slot masses. -/
def eval (d p q : ℝ) (w : Vec 7) := poly w + d*(w 2)^3 + p*(w 0)^3 + q*(w 1)^3

def restricted : Set (Vec 7) :=
  {w | w ∈ weights (Fin 7) ∧ 0.2 ≤ w 2 ∧ 0.034 ≤ w 0 ∧ w 0 ≤ 0.036 ∧
    0.044 ≤ w 1 ∧ w 1 ≤ 0.047}

def trial : Vec 7 :=
  ![0.035052,0.045688,0.214877,0.168669,0.137752,0.160252,0.237710]

theorem trial_mem : trial ∈ restricted := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [trial]
  all_goals norm_num [trial,Fin.sum_univ_seven]

theorem trial_bound : P₀ < eval Twin.A₀ P₀ P₀ trial := by
  norm_num [P₀,Twin.A₀,eval,poly,core,trial]

theorem poly_graph : IsGraph poly := by
  apply (graph_triples (V := Fin 7)
    [{0,1,4},{0,2,4},{0,1,5},{1,3,5},{2,4,5},{3,4,5},{1,2,6},
      {0,3,6},{2,3,6},{1,4,6},{3,4,6},{0,5,6},{2,5,6}] (by decide +kernel)).congr
  intro w
  simp [poly,core]
  ring

theorem slots {w : Vec 7} (hw : w ∈ weights (Fin 7)) :
    Slots (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) :=
  ⟨hw.1 _,hw.1 _,hw.1 _,hw.1 _,hw.1 _,hw.1 _,hw.1 _,
    (Fin.sum_univ_seven w).symm.trans hw.2⟩

end Erdos837.Intervals
