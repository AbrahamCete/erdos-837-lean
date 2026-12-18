import Erdos837.Criterion

/-!
# Scalar data for the split-edge recursion

All scores until the final density theorem are *unnormalized*.
The following choices give a shorter certificate than the tabulation of
profiles in the paper. We use one cubic upper envelope in the marked
mass and just two endpoint comparisons against each fixed trial.
-/

noncomputable section
namespace Erdos837.Split

def W : ℝ := 0.240417635 / 6
def q : ℝ := 0.3066
def cap (d : ℝ) : ℝ := W - (d - q)^2 * (0.23 - 0.21152 * (d - q))
def lo : ℝ := -0.245
def hi : ℝ := -0.2
def Zone (t : ℝ) := lo ≤ t ∧ t ≤ hi
def R : ℝ := -0.225
def L : ℝ := 0.04008965

def bonus (z : ℝ) := (max z 0)^3 / 27

def trial₀ (t : ℝ) := 0.040068865 + bonus (0.3081 + t)
def trial₁ (t : ℝ) := 0.040068619 + bonus (0.307906 + t)

/-- The unedited step after optimizing the two masses with sum `v`. -/
def core (x v c u : ℝ) := x*c*(u+v) + u*v^2/4

/-- At fixed normalized child and splits the contribution is affine in
the transfer argument `z`. Here `r = a'/c`, `b = w/c`. -/
def line (d p r b z : ℝ) := p + r*b*(d+z-r-b)

/-- Homogenization, defined also at zero child mass. -/
def gain (d p r b x v c : ℝ) :=
  c^3 * (p+r*b*(d-r-b)) + c^2 * (r*b) * (v-x)

def angle (x v c : ℝ) := (v-x)/c

theorem gain_eq {c : ℝ} (hc : 0 < c) (d p r b x v : ℝ) :
    gain d p r b x v c = c^3 * line d p r b (angle x v c) := by
  unfold gain line angle
  field_simp
  ring

structure Bound (d p : ℝ) : Prop where
  nonneg : 0 ≤ d
  le : d ≤ 1
  raw : p ≤ W
  marked : q ≤ d → p ≤ cap d

structure Feasible (x v c u : ℝ) : Prop where
  xn : 0 ≤ x
  vn : 0 ≤ v
  cn : 0 ≤ c
  un : 0 ≤ u
  total : x + v + c + u = 1

structure Active (x v c : ℝ) : Prop where
  xlo : 0.30 ≤ x
  xhi : x ≤ 0.316
  clo : 0.34 ≤ c
  chi : c ≤ 0.356
  next : Zone (angle x v c)

theorem R_zone : Zone R := by norm_num [Zone, lo, hi, R]
theorem W_lt_L : W < L := by norm_num [W, L]
theorem L_lt_trial₀ : L < trial₀ R := by norm_num [L, trial₀, bonus, R, max_def]
theorem L_lt_trial₁ : L < trial₁ R := by norm_num [L, trial₁, bonus, R, max_def]

theorem bonus_mono {x y : ℝ} (h : x ≤ y) : bonus x ≤ bonus y := by
  unfold bonus
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max h le_rfl) 3) (by norm_num)

theorem W_lt_trial₀ {t : ℝ} (ht : Zone t) : W < trial₀ t := by
  have h := bonus_mono (add_le_add_right ht.1 (0.3081 : ℝ))
  unfold trial₀
  refine lt_of_lt_of_le ?_ (add_le_add_right h _)
  norm_num [bonus, W, lo, max_def]

theorem W_lt_trial₁ {t : ℝ} (ht : Zone t) : W < trial₁ t := by
  have h := bonus_mono (add_le_add_right ht.1 (0.307906 : ℝ))
  unfold trial₁
  refine lt_of_lt_of_le ?_ (add_le_add_right h _)
  norm_num [bonus, W, lo, max_def]

theorem bonus_eq {z : ℝ} (h : 0 ≤ z) : bonus z = z^3/27 := by
  rw [bonus, max_eq_left h]

theorem bonus_zero {z : ℝ} (h : z ≤ 0) : bonus z = 0 := by
  rw [bonus, max_eq_right h]
  norm_num

/-- The gap between two translates of the positive cube is monotone. -/
theorem bonus_diff {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) :
    bonus (b+s) - bonus (a+s) ≤ bonus (b+t) - bonus (a+t) := by
  by_cases ha : 0 ≤ a+s
  · rw [bonus_eq ha, bonus_eq (show 0 ≤ b+s by linarith),
      bonus_eq (show 0 ≤ b+t by linarith), bonus_eq (show 0 ≤ a+t by linarith)]
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hst))
      (show 0 ≤ a+b+s+t by linarith)
    linarith
  · rw [bonus_zero (le_of_not_ge ha)]
    by_cases ha' : 0 ≤ a+t
    · by_cases hb : 0 ≤ b+s
      · rw [bonus_eq hb, bonus_eq ha', bonus_eq (show 0 ≤ b+t by linarith)]
        have h := pow_le_pow_left₀ (show 0 ≤ (a+t)+(b+s) by linarith)
          (show (a+t)+(b+s) ≤ b+t by linarith) 3
        linarith [mul_nonneg (mul_nonneg ha' hb) (add_nonneg ha' hb)]
      · rw [bonus_zero (le_of_not_ge hb)]
        linarith [bonus_mono (show a+t ≤ b+t by linarith)]
    · rw [bonus_zero (le_of_not_ge ha')]
      linarith [bonus_mono (show b+s ≤ b+t by linarith)]

theorem endpoint_bound {x d a p t : ℝ} (ht : Zone t)
    (hl : p + bonus (x+lo) ≤ a + bonus (d+lo))
    (hr : p + bonus (x+hi) ≤ a + bonus (d+hi)) :
    p + bonus (x+t) ≤ a + bonus (d+t) := by
  rcases le_total x d with h | h
  · linarith [bonus_diff h ht.1]
  · linarith [bonus_diff h ht.2]

end Erdos837.Split
