import Erdos837.Intervals.Operation
import Erdos837.Intervals.Corners
import Erdos837.Intervals.Certificates.Left
import Erdos837.Intervals.Certificates.Right
import Erdos837.Intervals.Certificates.Small

/-!
# The pure-vertex formula

The small-coordinate certificate includes quadratic penalties. It both
bounds the local maximum and forces every high-scoring point away from the
pure vertices into the restricted box.
-/

namespace Erdos837.Intervals
open Split (Vec)

variable {w : Vec 7} {d p q : ℝ}

private theorem small (hw : w ∈ weights (Fin 7)) (hx : w 0 ≤ 0.1) (hy : w 1 ≤ 0.1) :
    eval Twin.A₁ P₁ P₁ w + 0.002*((w 0-0.035052)^2+(w 1-0.045688)^2)
      + 0.00003*(w 2-0.214877)^2 ≤ P₁ := by
  have he := Certificate.small (slots hw) hx hy
  unfold eval poly core Twin.A₁ P₁
  linarith only [he]

private theorem large (hw : w ∈ weights (Fin 7)) (h : 0.1 ≤ w 0 ∨ 0.1 ≤ w 1) :
    eval Twin.A₁ P₀ P₀ w ≤ P₀ := by
  have hh := slots hw
  by_cases hc : 0.9 ≤ w 0 ∨ 0.9 ≤ w 1
  · unfold eval poly
    linarith only [corner hh hc]
  obtain ⟨hx,hy⟩ := not_or.mp hc
  unfold eval poly core Twin.A₁ P₀
  rcases h with h | h
  · linarith only [Certificate.large_x hh h (le_of_not_ge hx) (le_of_not_ge hy)]
  · linarith only [Certificate.large_y hh h (le_of_not_ge hx) (le_of_not_ge hy)]

private theorem outside (hw : w ∈ weights (Fin 7)) (ho : w ∉ restricted) :
    eval Twin.A₁ P₀ P₀ w ≤ P₀ := by
  by_cases h : 0.1 ≤ w 0 ∨ 0.1 ≤ w 1
  · exact large hw h
  obtain ⟨hx,hy⟩ := not_or.mp h
  have he := small hw (le_of_not_ge hx) (le_of_not_ge hy)
  have hp : P₀ ≤ P₁ := by norm_num [P₀,P₁]
  have hm := eval_mono (le_refl Twin.A₁) hp hp hw
  by_contra! h
  have hg : 0.002*((w 0-0.035052)^2+(w 1-0.045688)^2) + 0.00003*(w 2-0.214877)^2 <
      0.0000000004 := by
    have hh : P₁-P₀ = 0.0000000004 := by norm_num [P₀,P₁]
    linarith only [he,hm,h,hh]
  apply ho
  have h₀ := sq_nonneg (w 0-0.035052)
  have h₁ := sq_nonneg (w 1-0.045688)
  have h₂ := sq_nonneg (w 2-0.214877)
  refine ⟨hw,?_,?_,?_,?_,?_⟩
  · nlinarith only [hg,h₀,h₁,sq_nonneg (w 2-0.2)]
  · nlinarith only [hg,h₁,h₂,sq_nonneg (w 0-0.034)]
  · nlinarith only [hg,h₁,h₂,sq_nonneg (w 0-0.036)]
  · nlinarith only [hg,h₀,h₂,sq_nonneg (w 1-0.044)]
  · nlinarith only [hg,h₀,h₂,sq_nonneg (w 1-0.047)]

theorem box_bounds (hd : d ∈ Seeds) (hp : p ∈ Box) (hq : q ∈ Box) :
    P₀ < Ψ d p q ∧ Ψ d p q ≤ P₁ := by
  obtain ⟨w,hw,he,hm⟩ := local_max d p q
  refine ⟨trial_bound.trans_le ((eval_mono hd.1 hp.1 hq.1 trial_mem.1).trans
    (hm _ trial_mem)), ?_⟩
  apply he.trans_le
  apply (eval_mono hd.2 hp.2 hq.2 hw.1).trans
  have hs := small hw.1 (hw.2.2.2.1.trans (by norm_num)) (hw.2.2.2.2.2.trans (by norm_num))
  linarith only [hs,sq_nonneg (w 0-0.035052),sq_nonneg (w 1-0.045688),sq_nonneg (w 2-0.214877)]

private theorem cube_sum (hw : w ∈ weights (Fin 7)) : (w 0)^3 + (w 1)^3 ≤ 1 := by
  obtain ⟨_,_,hz,hu,hv,ha,hb,hs⟩ := slots hw
  have hc (i : Fin 7) : (w i)^3 ≤ w i := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (hw.1 i)
      (by simpa using pow_le_pow_left₀ (hw.1 i) (weight_le_one hw i) 2)
  linarith only [hc 0,hc 1,hz,hu,hv,ha,hb,hs]

theorem pure_formula (hd : d ∈ Seeds) (hp : p ∈ Box) (_hq : q ∈ Box) :
    Φ d p q = max (max p q) (Ψ d p q) := by
  obtain ⟨w,hw,he,hm⟩ := full_max d p q
  apply le_antisymm
  · by_cases hr : w ∈ restricted
    · obtain ⟨_,_,_,hl⟩ := local_max d p q
      exact le_max_of_le_right (he.trans_le (hl _ hr))
    apply le_max_of_le_left
    have ho := outside hw hr
    have h := eval_mono hd.2 (le_max_left p q) (le_max_right p q) hw
    have hi := mul_le_mul_of_nonneg_left (cube_sum hw)
      (sub_nonneg.mpr (hp.1.trans (le_max_left p q)))
    unfold eval at he ho h
    linarith only [hi,he,ho,h]
  · refine max_le (max_le ?_ ?_) (restricted_le d p q)
    · have h : ![1,0,0,0,0,0,0] ∈ weights (Fin 7) := by
        refine ⟨fun i => ?_,by norm_num [Fin.sum_univ_seven]⟩
        fin_cases i <;> norm_num
      simpa [eval,poly,core] using hm _ h
    · have h : ![0,1,0,0,0,0,0] ∈ weights (Fin 7) := by
        refine ⟨fun i => ?_,by norm_num [Fin.sum_univ_seven]⟩
        fin_cases i <;> norm_num
      simpa [eval,poly,core] using hm _ h

theorem agree (hd : d ∈ Seeds) (hp : p ∈ Box) (hq : q ∈ Box)
    (hl : p ≤ Ψ d p q) (hr : q ≤ Ψ d p q) : Φ d p q = Ψ d p q :=
  (pure_formula hd hp hq).trans (max_eq_right (max_le hl hr))

end Erdos837.Intervals
