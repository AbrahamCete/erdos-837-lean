import Erdos837.Split.Envelope
import Erdos837.Split.Chain

/-!
# Five-cycle chain: bounds and coordinates

We use a single quadratic loss in the excess marked mass rather than
a grid of profile ordinates. Scores in this namespace are unnormalized.
-/

noncomputable section
namespace Erdos837.Twin
open Split (Family bonus bonus_eq bonus_zero bonus_mono gain angle)

def W : ℝ := 0.04042390
def R : ℝ := -0.142
def L : ℝ := 0.04043340
def Zone (t : ℝ) := -0.168 ≤ t ∧ t ≤ -0.115

def trial₀ (t : ℝ) := 0.04041711 + bonus (0.245837+t)
def trial₁ (t : ℝ) := 0.04042189 + bonus (0.209933+t)

theorem trial_gap {t : ℝ} (ht : Zone t) : W + 1/10^8 < trial₁ t := by
  have hh := bonus_mono (add_le_add_right ht.1 (0.209933 : ℝ))
  rw [bonus_eq (by norm_num : (0 : ℝ) ≤ 0.209933 + -0.168)] at hh
  unfold trial₁ W
  linarith

theorem trial_order {t : ℝ} (ht : Zone t) : trial₁ t + 1/10^8 < trial₀ t := by
  have hh := Split.bonus_diff (by norm_num : (0.209933:ℝ) ≤ 0.245837) ht.1
  unfold trial₀ trial₁
  rw [bonus_eq (by norm_num : (0:ℝ) ≤ 0.245837 + -0.168),
    bonus_eq (by norm_num : (0:ℝ) ≤ 0.209933 + -0.168)] at hh
  linarith

structure Bound (d p : ℝ) : Prop where
  nonneg : 0 ≤ d
  le : d ≤ 1
  raw : p ≤ W
  marked : 0.24 ≤ d → p ≤ W - 0.05*(d-0.24)^2
  endpoint : p + (d+0.05)^3/27 ≤ 0.042885

def Tight (d p : ℝ) := 0.207 ≤ d → p ≤ W - 0.06*(d-0.207)^2

theorem Tight.bound {d p : ℝ} (h : Tight d p) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hw : p ≤ W) (he : p + (d+0.05)^3/27 ≤ 0.042885) : Bound d p := by
  refine ⟨hd,hd',hw,fun hh => ?_,he⟩
  nlinarith [h (by linarith), sq_nonneg (d-0.24)]

structure Good (G : Family) : Prop where
  bound : ∀ ⦃d p⦄, G d p → Bound d p
  trial : ∃ d p, G d p ∧ L ≤ p + bonus (d+R)

structure Terminal (G : Family) : Prop where
  bound : ∀ ⦃d p⦄, G d p → Bound d p
  trial : ∃ p, G 0.245837 p ∧ 0.04041711 ≤ p

theorem Terminal.good {G : Family} (h : Terminal G) : Good G := by
  obtain ⟨p,hp,h₀⟩ := h.trial
  exact ⟨h.bound,_,p,hp,by norm_num [L,R,bonus]; linarith⟩

/-- Slot order D, Z, X, S, C. -/
def core (d z x v c : ℝ) : ℝ := d*(z*(v+c)+x*c) + x*v*(z+c)

structure Feasible (d z x v c : ℝ) : Prop where
  dn : 0 ≤ d
  zn : 0 ≤ z
  xn : 0 ≤ x
  vn : 0 ≤ v
  cn : 0 ≤ c
  total : d+z+x+v+c=1

structure Active (d z x v c : ℝ) : Prop where
  dbox : |d-0.21| ≤ 0.014
  zbox : |z-0.173| ≤ 0.014
  xbox : |x-0.205| ≤ 0.014
  vbox : |v-0.171| ≤ 0.014
  cbox : |c-0.241| ≤ 0.014
  next : Zone (angle x v c)

variable {d z x v c : ℝ}

theorem Active.low (h : Active d z x v c) : 0.227 ≤ c := by linarith [(abs_le.mp h.cbox).1]

theorem Active.high (h : Active d z x v c) : c ≤ 0.255 := by linarith [(abs_le.mp h.cbox).2]

theorem Active.pos (h : Active d z x v c) : 0 < c := by linarith [h.low]

theorem Active.split (h : Active d z x v c) : c ≤ x+v := by
  linarith [(abs_le.mp h.xbox).1,(abs_le.mp h.vbox).1,h.high]

def Stage (G : Family) : Family := fun d y ↦
  ∃ z x v c a p r b : ℝ, G a p ∧ Feasible d z x v c ∧
    0 ≤ r ∧ r ≤ a ∧ 0 ≤ b ∧ c*b ≤ v ∧
    y = core d z x v c + gain a p r b x v c

def chain (G : Family) : ℕ → Family
  | 0 => G
  | n+1 => Stage (chain G n)

end Erdos837.Twin
