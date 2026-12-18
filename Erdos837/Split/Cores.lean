import Erdos837.Split.Peak
import Erdos837.Split.Parabola

/-!
# The two arms and the eight-slot selector

The paper numbers slots from 1. Coordinates below are zero-based.
The polar identities are polynomial identities on the entire space.
-/

noncomputable section
namespace Erdos837.Split

set_option maxHeartbeats 2000000

def armA (x : Vec 8) : ℝ :=
  x 0*x 2*x 3 +
  x 0*x 1*x 4 +
  x 0*x 2*x 4 +
  x 1*x 3*x 4 +
  x 0*x 3*x 5 +
  x 1*x 3*x 5 +
  x 2*x 3*x 6 +
  x 1*x 5*x 6 +
  x 2*x 5*x 6 +
  x 4*x 5*x 6 +
  x 1*x 2*x 7 +
  x 2*x 4*x 7 +
  x 3*x 4*x 7 +
  x 0*x 5*x 7 +
  x 4*x 5*x 7 +
  x 0*x 6*x 7 +
  x 1*x 6*x 7 +
  x 3*x 6*x 7

def armAD (y x : Vec 8) : ℝ :=
  ((y 0*x 2*x 3 + x 0*y 2*x 3 + x 0*x 2*y 3) +
    (y 0*x 1*x 4 + x 0*y 1*x 4 + x 0*x 1*y 4) +
    (y 0*x 2*x 4 + x 0*y 2*x 4 + x 0*x 2*y 4) +
    (y 1*x 3*x 4 + x 1*y 3*x 4 + x 1*x 3*y 4) +
    (y 0*x 3*x 5 + x 0*y 3*x 5 + x 0*x 3*y 5) +
    (y 1*x 3*x 5 + x 1*y 3*x 5 + x 1*x 3*y 5) +
    (y 2*x 3*x 6 + x 2*y 3*x 6 + x 2*x 3*y 6) +
    (y 1*x 5*x 6 + x 1*y 5*x 6 + x 1*x 5*y 6) +
    (y 2*x 5*x 6 + x 2*y 5*x 6 + x 2*x 5*y 6) +
    (y 4*x 5*x 6 + x 4*y 5*x 6 + x 4*x 5*y 6) +
    (y 1*x 2*x 7 + x 1*y 2*x 7 + x 1*x 2*y 7) +
    (y 2*x 4*x 7 + x 2*y 4*x 7 + x 2*x 4*y 7) +
    (y 3*x 4*x 7 + x 3*y 4*x 7 + x 3*x 4*y 7) +
    (y 0*x 5*x 7 + x 0*y 5*x 7 + x 0*x 5*y 7) +
    (y 4*x 5*x 7 + x 4*y 5*x 7 + x 4*x 5*y 7) +
    (y 0*x 6*x 7 + x 0*y 6*x 7 + x 0*x 6*y 7) +
    (y 1*x 6*x 7 + x 1*y 6*x 7 + x 1*x 6*y 7) +
    (y 3*x 6*x 7 + x 3*y 6*x 7 + x 3*x 6*y 7))/3

theorem armA_polar : Polar armA armAD := by
  intro x y a b
  unfold armA armAD
  ring

theorem armA_continuous : Continuous armA := by
  unfold armA
  fun_prop

def armB (x : Vec 7) : ℝ :=
  x 0*x 1*x 3 +
  x 1*x 2*x 3 +
  x 1*x 2*x 4 +
  x 0*x 3*x 4 +
  x 0*x 2*x 5 +
  x 1*x 4*x 5 +
  x 3*x 4*x 5 +
  x 2*x 3*x 6 +
  x 0*x 4*x 6 +
  x 2*x 4*x 6 +
  x 0*x 5*x 6 +
  x 1*x 5*x 6 +
  x 3*x 5*x 6

def armBD (y x : Vec 7) : ℝ :=
  ((y 0*x 1*x 3 + x 0*y 1*x 3 + x 0*x 1*y 3) +
    (y 1*x 2*x 3 + x 1*y 2*x 3 + x 1*x 2*y 3) +
    (y 1*x 2*x 4 + x 1*y 2*x 4 + x 1*x 2*y 4) +
    (y 0*x 3*x 4 + x 0*y 3*x 4 + x 0*x 3*y 4) +
    (y 0*x 2*x 5 + x 0*y 2*x 5 + x 0*x 2*y 5) +
    (y 1*x 4*x 5 + x 1*y 4*x 5 + x 1*x 4*y 5) +
    (y 3*x 4*x 5 + x 3*y 4*x 5 + x 3*x 4*y 5) +
    (y 2*x 3*x 6 + x 2*y 3*x 6 + x 2*x 3*y 6) +
    (y 0*x 4*x 6 + x 0*y 4*x 6 + x 0*x 4*y 6) +
    (y 2*x 4*x 6 + x 2*y 4*x 6 + x 2*x 4*y 6) +
    (y 0*x 5*x 6 + x 0*y 5*x 6 + x 0*x 5*y 6) +
    (y 1*x 5*x 6 + x 1*y 5*x 6 + x 1*x 5*y 6) +
    (y 3*x 5*x 6 + x 3*y 5*x 6 + x 3*x 5*y 6))/3

theorem armB_polar : Polar armB armBD := by
  intro x y a b
  unfold armB armBD
  ring

theorem armB_continuous : Continuous armB := by
  unfold armB
  fun_prop

def outer (x : Vec 8) : ℝ :=
  x 0*x 1*x 5 +
  x 2*x 3*x 5 +
  x 3*x 4*x 5 +
  x 0*x 2*x 6 +
  x 1*x 2*x 6 +
  x 0*x 4*x 6 +
  x 3*x 4*x 6 +
  x 1*x 5*x 6 +
  x 0*x 3*x 7 +
  x 1*x 3*x 7 +
  x 1*x 4*x 7 +
  x 2*x 4*x 7 +
  x 0*x 5*x 7 +
  x 4*x 5*x 7 +
  x 2*x 6*x 7 +
  x 3*x 6*x 7 +
  x 5*x 6*x 7

def outerD (y x : Vec 8) : ℝ :=
  ((y 0*x 1*x 5 + x 0*y 1*x 5 + x 0*x 1*y 5) +
    (y 2*x 3*x 5 + x 2*y 3*x 5 + x 2*x 3*y 5) +
    (y 3*x 4*x 5 + x 3*y 4*x 5 + x 3*x 4*y 5) +
    (y 0*x 2*x 6 + x 0*y 2*x 6 + x 0*x 2*y 6) +
    (y 1*x 2*x 6 + x 1*y 2*x 6 + x 1*x 2*y 6) +
    (y 0*x 4*x 6 + x 0*y 4*x 6 + x 0*x 4*y 6) +
    (y 3*x 4*x 6 + x 3*y 4*x 6 + x 3*x 4*y 6) +
    (y 1*x 5*x 6 + x 1*y 5*x 6 + x 1*x 5*y 6) +
    (y 0*x 3*x 7 + x 0*y 3*x 7 + x 0*x 3*y 7) +
    (y 1*x 3*x 7 + x 1*y 3*x 7 + x 1*x 3*y 7) +
    (y 1*x 4*x 7 + x 1*y 4*x 7 + x 1*x 4*y 7) +
    (y 2*x 4*x 7 + x 2*y 4*x 7 + x 2*x 4*y 7) +
    (y 0*x 5*x 7 + x 0*y 5*x 7 + x 0*x 5*y 7) +
    (y 4*x 5*x 7 + x 4*y 5*x 7 + x 4*x 5*y 7) +
    (y 2*x 6*x 7 + x 2*y 6*x 7 + x 2*x 6*y 7) +
    (y 3*x 6*x 7 + x 3*y 6*x 7 + x 3*x 6*y 7) +
    (y 5*x 6*x 7 + x 5*y 6*x 7 + x 5*x 6*y 7))/3

theorem outer_polar : Polar outer outerD := by
  intro x y a b
  unfold outer outerD
  ring

theorem outer_continuous : Continuous outer := by
  unfold outer
  fun_prop

def X (x : Vec 8) := x 0 + x 6
def V (x : Vec 8) := x 2 + x 5
def C (x : Vec 8) := x 1
def shiftArg (x : Vec 8) := V x - X x

def selector (a b : ℝ) (x : Vec 8) :=
  outer x + (C x)^3*a + (C x)^2*b*shiftArg x

def selectorD (a b : ℝ) (y x : Vec 8) :=
  outerD y x + C y*(C x)^2*a +
    ((C x)^2*shiftArg y + 2*C y*C x*shiftArg x)*b/3

theorem selector_polar (a b : ℝ) : Polar (selector a b) (selectorD a b) := by
  intro x y r s
  rw [selector, outer_polar]
  unfold selector selectorD C shiftArg V X
  ring

theorem selector_continuous (a b : ℝ) : Continuous (selector a b) := by
  unfold selector C shiftArg V X outer
  fun_prop

theorem C_continuous : Continuous C := continuous_apply 1

/-- Homogenized quadratic comparison. The shift in the child argument is
one third from the test vector and two thirds from the variable vector. -/
def majorant (j : Jet) (y x : Vec 8) :=
  let u := (2*shiftArg x + (shiftArg y / C y)*C x)/3 - j.t*C x
  outerD y x + C y*(j.a*(C x)^2 + j.b*C x*u + u^2/4)

theorem majorant_le {a b ε : ℝ} {j : Jet} {x y : Vec 8} (hy : 0 < C y)
    (h : ∀ z, a + b*z ≤ j.wide z + ε) :
    selectorD a b y x ≤ majorant j y x + C y*(C x)^2*ε := by
  by_cases hx : C x = 0
  · have hh : 0 ≤ C y*((2*shiftArg x)/3)^2/4 := by positivity
    simp only [selectorD, majorant, hx]
    linarith
  let z := (2*shiftArg x + (shiftArg y / C y)*C x)/3 / C x
  have he : selectorD a b y x = outerD y x + C y*(C x)^2*(a+b*z) := by
    unfold selectorD z
    field_simp
    ring
  have he' : majorant j y x = outerD y x + C y*(C x)^2*j.wide z := by
    unfold majorant Jet.wide z
    field_simp
  rw [he, he']
  linarith only [mul_le_mul_of_nonneg_left (h z) (mul_nonneg hy.le (sq_nonneg (C x)))]

theorem line_as_affine (d p r b z : ℝ) :
    line d p r b z = line d p r b 0 + r*b*z := by unfold line; ring

theorem selector_eq (d p r b : ℝ) (x : Vec 8) :
    selector (line d p r b 0) (r*b) x =
    outer x + gain d p r b (X x) (V x) (C x) := by
  unfold selector line gain shiftArg
  ring

end Erdos837.Split
