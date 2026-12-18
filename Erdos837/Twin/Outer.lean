import Erdos837.Twin.Base

/-! # The plain and capped six-slot selectors -/

noncomputable section
namespace Erdos837.Twin
open Split (Family bonus angle gain)

def A₀ : ℝ := 0.040430074
def A₁ : ℝ := 0.040430100
def F₀ : ℝ := 0.040430945
def F₁ : ℝ := 0.040430965

/-- Admissible cap and corresponding lower trial threshold. -/
inductive Mode : ℝ → ℝ → Prop where
  | plain : Mode 0 A₀
  | capped {a : ℝ} (hl : A₀ ≤ a) (hu : a ≤ A₁) : Mode a F₀

theorem Mode.bounds {a m : ℝ} (h : Mode a m) : 0 ≤ a ∧ a ≤ A₁ ∧ W < m := by
  cases h with
  | plain => norm_num [A₁,A₀,W]
  | capped hl hu => exact ⟨le_trans (by norm_num [A₀]) hl, hu, by norm_num [W,F₀]⟩

structure Outer (u b z x v c : ℝ) : Prop where
  un : 0 ≤ u
  bn : 0 ≤ b
  zn : 0 ≤ z
  xn : 0 ≤ x
  vn : 0 ≤ v
  cn : 0 ≤ c
  total : u+b+z+x+v+c=1

def outer (u b z x v c : ℝ) : ℝ :=
  x*u*z + u*b*v + x*z*v + b*z*v + x*b*c + u*b*c + b*z*c + x*v*c

structure Transmits (u x v c : ℝ) : Prop where
  un : 0.019 ≤ u
  ub : u ≤ 0.037
  low : 0.237 ≤ c
  high : c ≤ 0.255
  split : c ≤ x+v
  next : Zone (angle x v c)

theorem Transmits.pos {u x v c : ℝ} (h : Transmits u x v c) : 0 < c := by linarith [h.low]

/-- Retain the mass of U, for the later substitution of a finite cap. -/
def Top (G : Family) : Family := fun u y ↦
  ∃ b z x v c d p r w : ℝ, G d p ∧ Outer u b z x v c ∧
    0 ≤ r ∧ r ≤ d ∧ 0 ≤ w ∧ c*w ≤ v ∧
    y = outer u b z x v c + gain d p r w x v c

def Scores (G : Family) (a : ℝ) : Set ℝ :=
  {y | ∃ u p : ℝ, Top G u p ∧ p + a*u^3 = y}

end Erdos837.Twin
