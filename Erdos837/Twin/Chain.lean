import Erdos837.Twin.Step

/-!
# Quantitative comparison of consecutive profiles

The comparison is pointwise and does not assume that abstract families
attain their optima. Every input has a matching output at the new depth.
-/

noncomputable section
namespace Erdos837.Twin
open Split (Family bonus bonus_eq bonus_mono gain angle gain_eq line_reached)

variable {G H : Family} {d z x v c a p y : ℝ}

theorem step_upper (hg : Good G) (h : Stage G d y) :
    ∃ z x v c a p : ℝ, G a p ∧ Feasible d z x v c ∧ StepResult d z x v c y ∧
      y ≤ core d z x v c + c^3*(p+bonus (a+angle x v c)) := by
  obtain ⟨z,x,v,c,a,p,r,b,hg',hf,hr,hrd,hb,hv,rfl⟩ := h
  exact ⟨z,x,v,c,a,p,hg',hf,step_result hf ⟨hg.bound hg',hr,hrd,hb⟩ hv,
    add_le_add_right (Split.gain_le hf.cn hr hb) _⟩

theorem reach (h : Bound a p) (hc : 0 < c) (hv : 0 ≤ v) (hs : c ≤ x+v)
    (ht : Zone (angle x v c)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ a ∧ c*r ≤ v ∧
      gain a p r r x v c = c^3*(p+bonus (a+angle x v c)) := by
  obtain ⟨hl,hh⟩ := ht
  obtain ⟨r,hr,hrd,h₃,hp⟩ := line_reached h.nonneg h.le
    (show angle x v c ≤ 0 by linarith) (by linarith) p
  have he : c * angle x v c = v-x := by unfold angle; field_simp
  refine ⟨r,hr,hrd,?_,by rw [gain_eq hc,hp]⟩
  linarith only [he,hs,hv,mul_le_mul_of_nonneg_left h₃ hc.le]

theorem step_attain (hg : Good G) (hf : Feasible d z x v c)
    (ha : Active d z x v c) (h : G a p) :
    Stage G d (core d z x v c + c^3*(p+bonus (a+angle x v c))) := by
  obtain ⟨r,hr,hrd,hw,hp⟩ := reach (hg.bound h) ha.pos hf.vn ha.split ha.next
  exact ⟨z,x,v,c,a,p,r,r,h,hf,hr,hrd,hr,hw,by rw [hp]⟩

theorem step_trial (h : Good G) :
    ∃ p, Stage G 0.209933 p ∧ 0.04042189 ≤ p := by
  obtain ⟨d,p,hd,hp⟩ := h.trial
  have hf : Feasible 0.209933 0.173468 0.204753915 0.170480085 0.241365 := by
    constructor <;> norm_num
  have he : angle 0.204753915 0.170480085 0.241365 = R := by norm_num [angle,R]
  have ha : Active 0.209933 0.173468 0.204753915 0.170480085 0.241365 := by
    constructor <;> norm_num [abs_le,Zone,angle]
  refine ⟨_,step_attain h hf ha hd,?_⟩
  rw [he,core]
  unfold L at hp
  linarith

theorem Good.stage (h : Good G) : Good (Stage G) where
  bound _ _ hy := by
    obtain ⟨_,_,_,_,_,_,_,_,hr,_⟩ := step_upper h hy
    exact hr.bound
  trial := by
    obtain ⟨p,hp,hle⟩ := step_trial h
    exact ⟨0.209933,p,hp,by norm_num [L,R,bonus]; linarith⟩

theorem chain_good (h : Terminal G) (n : ℕ) : Good (chain G n) := by
  induction n with
  | zero => exact h.good
  | succ _ ih => exact ih.stage

theorem chain_tight (h : Terminal G) (n : ℕ) (hy : chain G (n+1) d y) : Tight d y := by
  obtain ⟨_,_,_,_,_,_,_,_,hr,_⟩ := step_upper (chain_good h n) hy
  exact hr.tight

theorem active_upper (hg : Good G) {t : ℝ} (ht : Zone t) (h : Stage G d y) :
    ∃ d' z x v c a p : ℝ, G a p ∧ Feasible d' z x v c ∧ Active d' z x v c ∧
      y+bonus (d+t) ≤ core d' z x v c + c^3*(p+bonus (a+angle x v c)) + bonus (d'+t) := by
  have hs : ∃ D Y, Stage G D Y ∧ trial₁ t ≤ Y+bonus (D+t) ∧ y+bonus (d+t) ≤ Y+bonus (D+t) := by
    rcases le_total (trial₁ t) (y+bonus (d+t)) with h₁|h₁
    · exact ⟨d,y,h,h₁,le_rfl⟩
    obtain ⟨p,hp,hl⟩ := step_trial hg
    exact ⟨_,_,hp,add_le_add_left hl _,h₁.trans (add_le_add_left hl _)⟩
  obtain ⟨D,Y,hY,h₁,h₂⟩ := hs
  obtain ⟨z,x,v,c,a,p,hp,hf,hr,hu⟩ := step_upper hg hY
  exact ⟨D,z,x,v,c,a,p,hp,hf,hr.transmit t ht h₁,h₂.trans (add_le_add_left hu _)⟩

/-- A signed uniform improvement after changing the child family. -/
def Improves (G H : Family) (δ : ℝ) :=
  ∀ ⦃t d y⦄, Zone t → G d y → ∃ D Y, H D Y ∧ y+bonus (d+t)+δ ≤ Y+bonus (D+t)

theorem Improves.step {δ ε : ℝ} (h : Improves G H δ) (hg : Good G) (hh : Good H)
    (he : ∀ c : ℝ, 0.227 ≤ c → c ≤ 0.255 → ε ≤ c^3*δ) :
    Improves (Stage G) (Stage H) ε := by
  intro t d y ht hy
  obtain ⟨D,z,x,v,c,a,p,hp,hf,ha,hu⟩ := active_upper hg ht hy
  obtain ⟨a',p',hp',hlt⟩ := h ha.next hp
  exact ⟨_,_,step_attain hh hf ha hp',by
    linarith only [hu, he c ha.low ha.high, mul_le_mul_of_nonneg_left hlt (pow_nonneg hf.cn 3)]⟩

def lowRate : ℝ := 0.227^3
def highRate : ℝ := 0.255^3

theorem descent (h : Terminal G) (n : ℕ) :
    Improves (chain G (n+1)) (chain G n) (lowRate^n/10^8) := by
  induction n with
  | zero =>
    intro t d y ht hy
    obtain ⟨_,_,_,_,_,_,_,_,hr,_⟩ := step_upper h.good hy
    obtain ⟨p,hp,hle⟩ := h.trial
    refine ⟨_,_,hp,?_⟩
    rw [pow_zero]
    exact (hr.gap _ ht).trans (add_le_add_left hle _)
  | succ n ih =>
    apply ih.step (chain_good h (n+1)) (chain_good h n)
    intro c hl _
    rw [pow_succ, mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3)
      (by unfold lowRate; positivity)

theorem reverse_descent (h : Terminal G) (n : ℕ) :
    Improves (chain G n) (chain G (n+1)) (-(highRate^n)) := by
  induction n with
  | zero =>
    intro t d y ht hy
    obtain ⟨p,hp,hle⟩ := step_trial h.good
    have hu := bonus_mono (show d+t ≤ 1 by linarith [(h.bound hy).le,ht.2])
    rw [bonus_eq (by norm_num : (0:ℝ) ≤ 1)] at hu
    have hw := (h.bound hy).raw
    unfold W at hw
    have hn : 0 ≤ bonus (0.209933+t) := by unfold bonus; positivity
    exact ⟨_,_,hp,by rw [pow_zero]; linarith⟩
  | succ n ih =>
    apply ih.step (chain_good h n) (chain_good h (n+1))
    intro c hl hh
    rw [pow_succ,mul_comm,mul_neg,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh 3)
      (by unfold highRate; positivity)

end Erdos837.Twin
