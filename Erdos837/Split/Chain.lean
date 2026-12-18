import Erdos837.Split.Step

/-!
# Recursion in two observable quantities

A marked family is the set of attainable pairs (marked mass, score).
The step keeps the actual split, not merely its optimal value. Later we
realize these sets as the complete weight images of finite three-graphs.
-/

noncomputable section
namespace Erdos837.Split

abbrev Family := ℝ → ℝ → Prop

structure Terminal (G : Family) : Prop where
  bound : ∀ ⦃d p⦄, G d p → Bound d p
  trial : ∃ p, G 0.3081 p ∧ 0.040068865 ≤ p

structure Good (G : Family) : Prop where
  bound : ∀ ⦃d p⦄, G d p → Bound d p
  trial : ∃ d p, G d p ∧ L ≤ p + bonus (d+R)

/-- The marked vertex has mass `x`. Within the combined mass `v`, the
two slots of type S have total mass `s`; the remaining mass is Z. -/
def Stage (G : Family) : Family := fun x y ↦
  ∃ v c u s d p r b : ℝ, G d p ∧ Feasible x v c u ∧ 0 ≤ s ∧ s ≤ v ∧
    0 ≤ r ∧ r ≤ d ∧ 0 ≤ b ∧ c*b ≤ s ∧
    y = x*c*(u+v) + u*s*(v-s) + gain d p r b x v c

def chain (G : Family) : ℕ → Family
  | 0 => G
  | n+1 => Stage (chain G n)

theorem Terminal.good {G : Family} (h : Terminal G) : Good G := by
  obtain ⟨p,hp,hle⟩ := h.trial
  exact ⟨h.bound, 0.3081,p,hp,L_lt_trial₀.le.trans (add_le_add_left hle _)⟩

theorem gain_le {d p r b x v c : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    gain d p r b x v c ≤ c^3*(p+bonus (d+angle x v c)) := by
  rcases hc.eq_or_lt with he|hc
  · subst c; simp [gain]
  rw [gain_eq hc]
  exact mul_le_mul_of_nonneg_left (line_le_bonus hr hb _ _ _) (by positivity)

theorem step_upper {G : Family} (hg : Good G) {x y : ℝ} (h : Stage G x y) :
    ∃ v c u d p : ℝ, G d p ∧ Feasible x v c u ∧ StepResult x v c y ∧
      y ≤ core x v c u + c^3*(p+bonus (d+angle x v c)) := by
  obtain ⟨v,c,u,s,d,p,r,b,hg',hf,_,hs,hr,hrd,hb,hbs,rfl⟩ := h
  have he : x*c*(u+v) + u*s*(v-s) ≤ core x v c u := by
    unfold core
    linarith only [mul_nonneg hf.un (sq_nonneg (v-2*s))]
  have hl := step_result hf (show LineData d p r b from ⟨hg.bound hg',hr,hrd,hb⟩) (hbs.trans hs)
  exact ⟨v,c,u,d,p,hg',hf,hl.weaken (add_le_add_left he _), add_le_add he
    (gain_le hf.cn hr hb)⟩

theorem Active.cp {x v c : ℝ} (ha : Active x v c) : 0 < c := by linarith [ha.clo]

theorem Active.eq {x v c : ℝ} (ha : Active x v c) :
    c * angle x v c = v-x := by
  unfold angle
  have := ha.cp
  field_simp

theorem step_attain {G : Family} {x v c u d p : ℝ} (hg : Good G) (hf : Feasible x v c u)
    (ha : Active x v c) (h : G d p) :
    Stage G x (core x v c u + c^3*(p+bonus (d+angle x v c))) := by
  have hd := hg.bound h
  obtain ⟨hl,hh⟩ := ha.next
  unfold lo at hl
  unfold hi at hh
  obtain ⟨r,hr,hrd,h₃,hp⟩ := line_reached hd.nonneg hd.le
    (show angle x v c ≤ 0 by linarith) (by linarith) p
  have hm := mul_le_mul_of_nonneg_left hl hf.cn
  have hw : c*r ≤ v/2 := by
    linarith only [ha.eq,hm,ha.xlo,ha.chi,mul_le_mul_of_nonneg_left h₃ hf.cn]
  refine ⟨v,c,u,v/2,d,p,r,r,h,hf,by linarith [hf.vn],by linarith [hf.vn],hr,hrd,hr,hw,?_⟩
  rw [gain_eq ha.cp, hp, core]
  ring

theorem step_trial {G : Family} (h : Good G) :
    ∃ p, Stage G 0.307906 p ∧ 0.040068619 ≤ p := by
  obtain ⟨d,p,hd,hp⟩ := h.trial
  have hf : Feasible 0.307906 0.22951825 0.34839 0.11418575 :=
    ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have he : angle 0.307906 0.22951825 0.34839 = R := by norm_num [angle,R]
  have ha : Active 0.307906 0.22951825 0.34839 :=
    ⟨by norm_num,by norm_num,by norm_num,by norm_num,he.symm ▸ R_zone⟩
  refine ⟨_,step_attain h hf ha hd,?_⟩
  rw [he,core]
  unfold L at hp
  linarith

theorem Good.stage {G : Family} (h : Good G) : Good (Stage G) where
  bound _ _ hy := by
    obtain ⟨_,_,_,_,_,_,_,hr,_⟩ := step_upper h hy
    exact hr.bound
  trial := by
    obtain ⟨p,hp,hle⟩ := step_trial h
    exact ⟨0.307906,p,hp,L_lt_trial₁.le.trans (add_le_add_left hle _)⟩

theorem chain_good {G : Family} (h : Terminal G) (n : ℕ) : Good (chain G n) := by
  induction n with
  | zero => exact h.good
  | succ _ ih => exact ih.stage

/-- Strict domination on the whole active interval, with no choice of
an optimizing weighting built into the statement. -/
theorem descent {G : Family} (h : Terminal G) (n : ℕ) {t x y : ℝ} (ht : Zone t)
    (hy : chain G (n+1) x y) :
    ∃ d p, chain G n d p ∧ y+bonus (x+t) < p+bonus (d+t) := by
  induction n generalizing t x y with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,hr,_⟩ := step_upper h.good hy
    obtain ⟨p,hp,hle⟩ := h.trial
    exact ⟨_,_,hp,(hr.first t ht).trans_le (add_le_add_left hle _)⟩
  | succ n ih =>
    obtain ⟨v,c,u,d,p,hp,hf,hr,hup⟩ := step_upper (chain_good h (n+1)) hy
    by_cases hh : y+bonus (x+t) < trial₁ t
    · obtain ⟨p₀,h₀,hle⟩ := step_trial (chain_good h n)
      exact ⟨_,_,h₀,hh.trans_le (add_le_add_left hle _)⟩
    have ha := hr.transmit t ht (le_of_not_gt hh)
    obtain ⟨d',p',hp',hlt⟩ := ih ha.next hp
    refine ⟨x,_,step_attain (chain_good h n) hf ha hp',?_⟩
    exact add_lt_add_left (hup.trans_lt (add_lt_add_right
      (mul_lt_mul_of_pos_left hlt (pow_pos ha.cp 3)) _)) _

end Erdos837.Split
