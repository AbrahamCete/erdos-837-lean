import Erdos837.Split.FullSupport
import Erdos837.Split.Certificates.Selector

/-!
# The selector

For a fixed child weighting and fixed relative split, forget the upper
constraint on the mass split off S. The relaxed objective is a cubic
on the outer simplex. A supported maximum above the trial must then
transmit an angle in the active interval; on this region the optimal
split is feasible in the actual graph.
-/

noncomputable section
namespace Erdos837.Split
open Certificate

def Top (G : Family) (y : ℝ) : Prop :=
  ∃ (w : Vec 8) (d p r b : ℝ), w ∈ weights (Fin 8) ∧ G d p ∧
    0 ≤ r ∧ r ≤ d ∧ 0 ≤ b ∧ C w*b ≤ w 5 ∧
    y = selector (line d p r b 0) (r*b) w

structure Transmits (w : Vec 8) : Prop where
  wt : w ∈ weights (Fin 8)
  cp : 0 < C w
  room : C w ≤ 3*w 5
  zone : Zone (angle (X w) (V w) (C w))

theorem point_transmits : Transmits point := by
  refine ⟨point_weight,by norm_num [C,point],by norm_num [C,point],?_⟩
  rw [point_angle]; norm_num [Zone,j00,lo,hi]

theorem top_attain {G : Family} {d p : ℝ} {w : Vec 8} (hg : Good G)
    (hw : Transmits w) (h : G d p) :
    Top G (outer w + C w^3*(p+bonus (d+angle (X w) (V w) (C w)))) := by
  obtain ⟨hl,hh⟩ := hw.zone
  unfold lo at hl
  unfold hi at hh
  obtain ⟨r,hr,hrd,h₃,hp⟩ := line_reached (hg.bound h).nonneg (hg.bound h).le
    (show angle (X w) (V w) (C w) ≤ 0 by linarith) (by linarith) p
  have he : 3*r ≤ 1 := by linarith
  refine ⟨w,d,p,r,r,hw.wt,h,hr,hrd,hr,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left he hw.cp.le,hw.room]
  · rw [selector_eq,gain_eq hw.cp,hp]

theorem top_trial {G : Family} (hg : Good G) : ∃ y, Top (Stage G) y ∧ trial < y := by
  obtain ⟨p,hp,h⟩ := step_trial hg
  refine ⟨_,top_attain hg.stage point_transmits hp,?_⟩
  rw [point_angle]
  exact point_coarse.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left h _) (pow_nonneg point_transmits.cp.le 3)) _)

theorem top_lower {G : Family} (h : Terminal G) (m : ℕ) :
    ∃ y, Top (chain G (m+23)) y ∧ lower ≤ y := by
  obtain ⟨d,p,hp,h₀⟩ := (sharp_profile h m).lower
  refine ⟨_,top_attain (chain_good h _) point_transmits hp,?_⟩
  rw [point_angle]
  exact point_sharp.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₀
    (pow_nonneg point_transmits.cp.le 3)) _)

theorem W_lt_trial : W < trial := by norm_num [W, trial]

theorem relax {G : Family} {y : ℝ} (hg : Good G) (hy : Top G y) (ht : trial < y) :
    ∃ (w : Vec 8) (d p r b : ℝ), G d p ∧ LineData d p r b ∧
      TopPeak d p r b w ∧ y ≤ selector (line d p r b 0) (r*b) w ∧
      selector (line d p r b 0) (r*b) w ≤ selectorD (line d p r b 0) (r*b) point w := by
  obtain ⟨z,d,p,r,b,hz,hp,hr,hd,hb,hs,rfl⟩ := hy
  have hl : LineData d p r b := ⟨hg.bound hp,hr,hd,hb⟩
  have hhigh := W_lt_trial.trans ht
  have hc : C z ≤ 0.95 := by
    by_contra! h
    have hf := outer_feasible hz
    rw [selector_eq] at hhigh
    exact hhigh.not_ge (large_child hl hf.xn h.le
      (by linarith [hf.total,hf.xn,hf.vn,hf.un])
      (hs.trans (le_add_of_nonneg_left (hz.1 2) : z 5 ≤ V z))
      (by linarith [hf.total,hf.xn,hf.un]) (outer_half hz))
  obtain ⟨w,hm,hle⟩ := peak_exists (selector_continuous (line d p r b 0) (r*b))
    C_continuous hz hc
  have hw := hhigh.trans_le hle
  have hs' : C w < 0.95 := by
    refine lt_of_le_of_ne hm.cut fun h => ?_
    have hf := outer_feasible hm.wt
    rw [selector_eq] at hw
    exact hw.not_ge (at_cut hl hf.xn h (by linarith [hf.total,hf.xn,hf.un]) (outer_half hm.wt))
  have hfull := full_support hm hl hs' hw
  exact ⟨w,d,p,r,b,hp,hl,hm,hle,hm.compare C_continuous hs' (selector_polar _ _)
    point point_weight.2 (fun i hi => (hfull i hi).elim)⟩

private theorem close_to_center {x y z : ℝ}
    (h : 0.002*(x^2 + y^2 + z^2) ≤ 0.00000000003) :
    -0.00013 ≤ x ∧ x ≤ 0.00013 ∧ -0.00013 ≤ y ∧
      -0.00013 ≤ z ∧ z ≤ 0.00013 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [h,hy,hz,sq_nonneg (x+0.00013)]
  · nlinarith only [h,hy,hz,sq_nonneg (x-0.00013)]
  · nlinarith only [h,hx,hz,sq_nonneg (y+0.00013)]
  · nlinarith only [h,hx,hy,sq_nonneg (z+0.00013)]
  · nlinarith only [h,hx,hy,sq_nonneg (z-0.00013)]

theorem localize {w : Vec 8} (hw : w ∈ weights (Fin 8))
    (h : trial < majorant rough point w) : Transmits w := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := close_to_center
    (x := C w-C point) (y := w 5-point 5) (z := shiftArg w - j00.t*C w)
    (by linarith only [rough_selector hw,h])
  have hlo : 0.0171 ≤ C point := by norm_num [C,point]
  have hhi : C point ≤ 0.0172 := by norm_num [C,point]
  have hs : 0.18 ≤ point 5 := by norm_num [point]
  have hcp : 0.016 ≤ C w := by linarith
  have hc : 0 < C w := by linarith
  refine ⟨hw,hc,by linarith,?_,?_⟩
  · apply (le_div_iff₀ hc).mpr
    change lo*C w ≤ shiftArg w
    have hθ : -0.211 ≤ j00.t := by norm_num [j00]
    unfold lo
    linarith only [h₄, hcp, mul_le_mul_of_nonneg_right hθ hc.le]
  · apply (div_le_iff₀ hc).mpr
    change shiftArg w ≤ hi*C w
    have hθ : j00.t ≤ -0.209 := by norm_num [j00]
    unfold hi
    linarith only [h₅, hcp, mul_le_mul_of_nonneg_right hθ hc.le]

theorem top_descent {G : Family} (hg : Terminal G) (n : ℕ) {y : ℝ}
    (hy : Top (chain G (n+2)) y) :
    ∃ z, Top (chain G (n+1)) z ∧ y < z := by
  rcases le_or_gt y trial with h|h
  · obtain ⟨z,hz,h₁⟩ := top_trial (chain_good hg n)
    exact ⟨z,hz,h.trans_lt h₁⟩
  obtain ⟨w,d,p,r,b,hp,hl,hm,h₁,h₂⟩ := relax (chain_good hg _) hy h
  have hw := localize hm.wt
    (h.trans_le (h₁.trans (h₂.trans (positive_child hl point_transmits.cp))))
  obtain ⟨d',p',hp',hlt⟩ := descent hg (n+1) hw.zone hp
  refine ⟨_,top_attain (chain_good hg _) hw hp',?_⟩
  rw [selector_eq] at h₁
  exact h₁.trans_lt (add_lt_add_right ((gain_le hw.cp.le hl.rn hl.bn).trans_lt
    (mul_lt_mul_of_pos_left hlt (pow_pos hw.cp 3))) _)

theorem top_upper {G : Family} (hg : Terminal G) (m : ℕ) {y : ℝ}
    (hy : Top (chain G (m+23)) y) : y ≤ upper := by
  rcases le_or_gt y trial with h|h
  · exact h.trans (by norm_num [trial,upper])
  obtain ⟨w,d,p,r,b,hp,hl,hm,h₁,h₂⟩ := relax (chain_good hg _) hy h
  refine h₁.trans (h₂.trans ((majorant_le point_transmits.cp ?_).trans (sharp_selector hm.wt)))
  intro z
  rw [← line_as_affine]
  exact sharp_line hg hp hl z

end Erdos837.Split
