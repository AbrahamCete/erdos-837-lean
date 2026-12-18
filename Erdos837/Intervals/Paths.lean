import Erdos837.Intervals.Mesh

/-!
# Varying precisely the paths with prescribed turn counts

`span j k l` bounds the total available increase from below. It contains
the path count. The upper bound `gap j k l` for one step does not. Pascal's
identity allows us to prove both estimates at once without storing arrays
of nodes or enumerating all permutations of the turns.
-/

noncomputable section
namespace Erdos837.Intervals
open Twin (digit digit_lower digit_upper digit_strict digitConstant digitConstant_pos
  lowRate highRate)

def span (j k l : ℕ) : ℝ :=
  ((k+l).choose k : ℝ) * (0.2^3*digitConstant) * lowRate^j *
    (0.034^3*lowRate)^k * (0.044^3*lowRate)^l

def gap (j k l : ℕ) : ℝ :=
  highRate^j * (0.036^3*highRate)^k * (0.047^3*highRate)^l

theorem span_pos (j k l : ℕ) : 0 < span j k l := by
  have hc : 0 < (k+l).choose k := Nat.choose_pos (by omega)
  have := digitConstant_pos
  unfold span lowRate
  positivity

private theorem left_gap (j k l : ℕ) : gap j (k+1) l = 0.036^3 * gap (j+1) k l := by
  unfold gap
  rw [pow_succ,pow_succ]
  ring

private theorem right_gap (j k l : ℕ) : gap j k (l+1) = 0.047^3 * gap (j+1) k l := by
  unfold gap
  rw [pow_succ,pow_succ]
  ring

private theorem left_only (j k : ℕ) : span j (k+1) 0 = 0.034^3 * span (j+1) k 0 := by
  simp [span,pow_succ]
  ring

private theorem right_only (j l : ℕ) : span j 0 (l+1) = 0.044^3 * span (j+1) 0 l := by
  simp [span,pow_succ]
  ring

private theorem both (j k l : ℕ) :
    span j (k+1) (l+1) = 0.034^3 * span (j+1) k (l+1) + 0.044^3 * span (j+1) (k+1) l := by
  unfold span
  rw [show (k+1)+(l+1) = (k+l+1)+1 by omega,Nat.choose_succ_succ',
    show (k+1)+l = k+l+1 by omega,show k+(l+1) = k+l+1 by omega]
  push_cast
  simp only [pow_succ]
  ring

/-- Starting at a tree of depth `k+l`, vary the new bottom digits with
exactly `k` left turns and `l` right turns. -/
theorem vary (j k l : ℕ) {y : ℝ} (h : Reach (k+l) j y) :
    ∃ t, span j k l ≤ t-y ∧ Mesh (Reach (k+l+1) j) (gap j k l) y t := by
  induction k generalizing j l y with
  | zero =>
    induction l generalizing j y with
    | zero =>
      change y = v (j+1) at h
      subst y
      let x := v (j+2)
      have hd := (digit_strict j.lt_succ_self).le
      have he : v (j+1) = Ψ (digit (j+1)) x x := recurrence _
      refine ⟨Ψ (digit j) x x,?_,.step (Reach.bottom _ _)
        (Reach.branch (Or.inl rfl) rfl rfl) (he.trans_le (mono hd le_rfl le_rfl)) ?_⟩
      · simp only [span,Nat.add_zero,Nat.choose_self,Nat.cast_one,pow_zero,mul_one,one_mul]
        linarith only [digit_lower j,he,lower hd (le_refl x) (le_refl x)]
      · simp only [gap,pow_zero,mul_one]
        linarith only [digit_upper j,he,upper hd (le_refl x) (le_refl x)]
    | succ l ih =>
      obtain ⟨d,x,z,hd,hx,hz,rfl⟩ := h
      obtain ⟨t,ht,hm⟩ := ih (j+1) hz
      have hzt : z ≤ t := by linarith only [ht,span_pos (j+1) 0 l]
      refine ⟨Ψ d x t,?_,?_⟩
      · rw [right_only]
        linarith only [ht,lower (le_refl d) (le_refl x) hzt]
      · rw [right_gap]
        exact hm.rightBranch hd hx.next
  | succ k ih =>
    induction l generalizing j y with
    | zero =>
      obtain ⟨d,x,z,hd,hx,hz,rfl⟩ := h
      obtain ⟨t,ht,hm⟩ := ih (j+1) 0 hx
      have hxt : x ≤ t := by linarith only [ht,span_pos (j+1) k 0]
      refine ⟨Ψ d t z,?_,?_⟩
      · rw [left_only]
        linarith only [ht,lower (le_refl d) hxt (le_refl z)]
      · rw [left_gap]
        exact hm.leftBranch hd hz.next
    | succ l ih' =>
      obtain ⟨d,x,z,hd,hx,hz,rfl⟩ := h
      have he : k+(l+1) = k+1+l := by omega
      obtain ⟨a,ha,ma⟩ := ih (j+1) (l+1) (y := x) (by rw [he]; exact hx)
      obtain ⟨b,hb,mb⟩ := ih' (j+1) hz
      have hxa : x ≤ a := by linarith only [ha,span_pos (j+1) k (l+1)]
      have hzb : z ≤ b := by linarith only [hb,span_pos (j+1) (k+1) l]
      refine ⟨Ψ d a b,?_,?_⟩
      · rw [both]
        linarith only [ha,hb,lower (le_refl d) hxa hzb]
      · rw [he] at ma
        have h₁ := ma.leftBranch hd hz.next
        have h₂ := mb.rightBranch hd ma.right
        rw [← left_gap] at h₁
        rw [← right_gap] at h₂
        exact h₁.append h₂

end Erdos837.Intervals
