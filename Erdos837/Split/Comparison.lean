import Erdos837.Split.Cores

/-! # Reductions shared by the finite support certificates -/

noncomputable section
namespace Erdos837.Split

theorem single_edge {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y+z = 1) :
    x*y*z ≤ 1/27 := by
  have hh := edit_le_bonus hx hy 1
  rw [bonus_eq (by norm_num),one_pow] at hh
  rwa [show 1-x-y=z by linarith] at hh

def rest (w : Vec 8) := w 3 + w 4 + w 7

theorem outer_feasible {w : Vec 8} (hw : w ∈ weights (Fin 8)) :
    Feasible (X w) (V w) (C w) (rest w) := by
  have hh := hw.2
  rw [Fin.sum_univ_eight] at hh
  exact ⟨add_nonneg (hw.1 _) (hw.1 _),add_nonneg (hw.1 _) (hw.1 _),hw.1 _,
    add_nonneg (add_nonneg (hw.1 _) (hw.1 _)) (hw.1 _), by unfold X V C rest; linarith⟩

abbrev TopPeak (d p r b : ℝ) (w : Vec 8) :=
  Peak (selector (line d p r b 0) (r*b)) C w

theorem neutral {d p r b : ℝ} {w y : Vec 8} (hl : LineData d p r b)
    (hy : C y = 0) (hz : C w = 0 ∨ shiftArg y ≤ 0) :
    selectorD (line d p r b 0) (r*b) y w ≤ outerD y w := by
  rw [selectorD,hy]
  rcases hz with h|h
  · rw [h]; simp
  · linarith only [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (C w)) h) (mul_nonneg hl.rn hl.bn)]

theorem positive_child {d p r b : ℝ} {w y : Vec 8} (hl : LineData d p r b)
    (hy : 0 < C y) :
    selectorD (line d p r b 0) (r*b) y w ≤ majorant rough y w := by
  have h := majorant_le (x := w) (j := rough) (a := line d p r b 0)
    (b := r*b) (ε := 0) hy (fun z => by
      rw [← line_as_affine,add_zero]; exact rough_line hl z)
  simpa using h

/-- Some small supports are ordinary step faces. This bound works even
when the split parameter has been relaxed away from the top graph. -/
theorem step_face {d p r b : ℝ} {w : Vec 8} (hl : LineData d p r b)
    (hm : TopPeak d p r b w) (he : outer w ≤ core (X w) (V w) (C w) (rest w)) :
    selector (line d p r b 0) (r*b) w ≤ W := by
  have hf := outer_feasible hm.wt
  have h := step_caps hf hm.cut (gain_caps hl hf.cn)
  rw [selector_eq]
  exact (add_le_add_left he _).trans h.bound.raw

theorem outer_half {x : Vec 8} (hw : x ∈ weights (Fin 8)) :
    outer x ≤ (1-C x)^2/2 := by
  have hf := outer_feasible hw
  have h : X x + V x + rest x = 1 - C x := by linarith [hf.total]
  have hy : 1 = X x + V x + C x + rest x := hf.total.symm
  have h0 := hw.1 0
  have h1 := hw.1 1
  have h2 := hw.1 2
  have h3 := hw.1 3
  have h4 := hw.1 4
  have h5 := hw.1 5
  have h6 := hw.1 6
  have h7 := hw.1 7
  rw [← h]
  conv_rhs => rw [← one_mul ((X x+V x+rest x)^2),hy]
  unfold outer X V C rest
  apply sub_nonneg.mp
  ring_nf
  positivity

end Erdos837.Split
