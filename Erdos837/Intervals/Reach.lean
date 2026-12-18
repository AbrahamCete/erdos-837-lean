import Erdos837.Intervals.Ladder

/-!
# Truncated binary trees

`Reach k j` records root values without naming the individual nodes. Trees
at the next height contain the previous ones by choosing the lower digit
at every new leaf.
-/

namespace Erdos837.Intervals
open Twin (digit digit_box digit_value digit_strict)

def Seed (j : ℕ) (d : ℝ) : Prop := d = digit j ∨ d = digit (j+1)

def Reach : ℕ → ℕ → ℝ → Prop
  | 0, j, y => y = v (j+1)
  | k+1, j, y => ∃ d x z, Seed j d ∧ Reach k (j+1) x ∧ Reach k (j+1) z ∧ y = Ψ d x z

variable {k j : ℕ} {d x y z : ℝ}

theorem Reach.branch (hd : Seed j d) (hx : Reach k (j+1) x) (hz : Reach k (j+1) z) :
    Reach (k+1) j (Ψ d x z) :=
  ⟨d,x,z,hd,hx,hz,rfl⟩

theorem Reach.next (h : Reach k j y) : Reach (k+1) j y := by
  induction k generalizing j y with
  | zero =>
    change y = v (j+1) at h
    exact ⟨digit (j+1),v (j+2),v (j+2),Or.inr rfl,rfl,rfl,h.trans (recurrence _)⟩
  | succ k ih =>
    obtain ⟨d,x,z,hd,hx,hz,rfl⟩ := h
    exact Reach.branch hd (ih hx) (ih hz)

theorem Reach.bottom (k j : ℕ) : Reach k j (v (j+1)) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih.next

theorem Reach.valid (h : Reach k j y) : y ∈ Set.Icc (v (j+1)) (v j) ∧ Below y := by
  induction k generalizing j y with
  | zero =>
    change y = v (j+1) at h
    rw [h]
    exact ⟨⟨le_rfl,(v_strict j.lt_succ_self).le⟩,v_below _⟩
  | succ k ih =>
    obtain ⟨d,x,z,hd,hx,hz,rfl⟩ := h
    obtain ⟨⟨hxl,hxu⟩,hxb⟩ := ih hx
    obtain ⟨⟨hzl,hzu⟩,hzb⟩ := ih hz
    have dd : d ∈ Seeds ∧ IsValue d ∧ digit (j+1) ≤ d ∧ d ≤ digit j := by
      rcases hd with rfl | rfl
      · exact ⟨digit_box _,digit_value _,(digit_strict j.lt_succ_self).le,le_rfl⟩
      · exact ⟨digit_box _,digit_value _,le_rfl,(digit_strict j.lt_succ_self).le⟩
    have hl := (recurrence (j+1)).trans_le (mono dd.2.2.1 hxl hzl)
    have hu := (mono dd.2.2.2 hxu hzu).trans_eq (recurrence j).symm
    have bx : x ∈ Box := ⟨(v_box _).1.trans hxl,hxu.trans (v_box _).2⟩
    have bz : z ∈ Box := ⟨(v_box _).1.trans hzl,hzu.trans (v_box _).2⟩
    exact ⟨⟨hl,hu⟩,Below.op dd.2.1 hxb hzb
      (agree dd.1 bx bz (hxu.trans hl) (hzu.trans hl))⟩

end Erdos837.Intervals
