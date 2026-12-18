import Erdos837.Split.Comparison

/-!
Quadratic upper bounds on pair-covered supports. The digits in each
lemma name are the one-based vertex numbers. A directional comparison
reduces the cubic to a quadratic, bounded by explicit squares and
nonnegative monomials.
-/

namespace Erdos837.Split.Certificate
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192


theorem outer_on_248 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 = 0) (h5 : w 5 = 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 2/5, 0, 3/10, 0, 0, 0, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h3, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((positive_child hl (by norm_num [C,y])).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      4800*(69*w 1 - 37*w 3 - 37*w 7)^2 +
      1200*(185*w 3 - 176*w 7)^2 +
      4036800*(w 7)^2 +
      576967*w 1^2 + 675854*w 1*w 3 + 675854*w 1*w 7 + 442327*w 3^2 + 1168654*w 3*w 7 + 304327*w 7^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h2, h4, h5, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_258 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 = 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 2/5, 0, 0, 3/10, 0, 0, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h4, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((positive_child hl (by norm_num [C,y])).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n4 := hm.wt.1 4
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      4800*(69*w 1 - 37*w 4 - 37*w 7)^2 +
      1200*(185*w 4 - 176*w 7)^2 +
      4036800*(w 7)^2 +
      576967*w 1^2 + 675854*w 1*w 4 + 675854*w 1*w 7 + 442327*w 4^2 + 1168654*w 4*w 7 + 304327*w 7^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h2, h3, h5, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1237 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 = 0) (h4 : w 4 = 0)
    (h5 : w 5 = 0) (h6 : w 6 ≠ 0) (h7 : w 7 = 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![3/10, 0, 3/10, 0, 0, 0, 2/5, 0]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h6]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      120000*(20*w 0 + 19*w 1 - 15*w 2 - 6*w 6)^2 +
      120000*(6*w 1 - 2*w 2 - w 6)^2 +
      120000*(13*w 2 - 16*w 6)^2 +
      9720000*(w 6)^2 +
      83527*w 0^2 + 4967054*w 0*w 1 + 8167054*w 0*w 2 + 4967054*w 0*w 6 + 443527*w 1^2 +
      7447054*w 1*w 2 + 4967054*w 1*w 6 + 323527*w 2^2 + 4007054*w 2*w 6 + 3203527*w 6^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h3, h4, h5, h7]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1248 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 = 0)
    (h5 : w 5 = 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![3/10, 0, 0, 2/5, 0, 0, 0, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h3, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      120000*(20*w 0 + 19*w 1 - 6*w 3 - 15*w 7)^2 +
      120000*(6*w 1 - w 3 - 2*w 7)^2 +
      120000*(19*w 3 - 11*w 7)^2 +
      4320000*(w 7)^2 +
      83527*w 0^2 + 4967054*w 0*w 1 + 4967054*w 0*w 3 + 8167054*w 0*w 7 + 443527*w 1^2 +
      4967054*w 1*w 3 + 7447054*w 1*w 7 + 323527*w 3^2 + 4247054*w 3*w 7 + 1763527*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h2, h4, h5, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1257 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 = 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 = 0) (h6 : w 6 ≠ 0) (h7 : w 7 = 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![3/10, 0, 0, 0, 2/5, 0, 3/10, 0]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h4, h6]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n4 := hm.wt.1 4
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      120000*(20*w 0 - 6*w 4 - 15*w 6)^2 +
      120000*(11*w 1 + w 4 - w 6)^2 +
      120000*(19*w 4 - 11*w 6)^2 +
      5880000*(w 6)^2 +
      83527*w 0^2 + 96167054*w 0*w 1 + 4967054*w 0*w 4 + 8167054*w 0*w 6 + 33563527*w 1^2 +
      93527054*w 1*w 4 + 98807054*w 1*w 6 + 323527*w 4^2 + 4967054*w 4*w 6 + 563527*w 6^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h2, h3, h5, h7]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1268 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 = 0) (h4 : w 4 = 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![3/10, 0, 0, 0, 0, 3/10, 0, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h5, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n5 := hm.wt.1 5
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      120000*(20*w 0 - 6*w 1 - 15*w 5 - 6*w 7)^2 +
      120000*(19*w 1 - 11*w 5 + 18*w 7)^2 +
      120000*(7*w 5 - 2*w 7)^2 +
      4320000*(w 7)^2 +
      83527*w 0^2 + 4967054*w 0*w 1 + 8167054*w 0*w 5 + 4967054*w 0*w 7 + 443527*w 1^2 +
      4727054*w 1*w 5 + 5447054*w 1*w 7 + 683527*w 5^2 + 5447054*w 5*w 7 + 83527*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h2, h3, h4, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2358 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 = 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 1/5, 1/5, 0, 3/10, 0, 0, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h2, h4, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((positive_child hl (by norm_num [C,y])).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n4 := hm.wt.1 4
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3600*(130*w 1 + 129*w 2 - 79*w 4 - 79*w 7)^2 +
      3600*(27*w 2 - 7*w 4 - 7*w 7)^2 +
      3600*(183*w 4 - 181*w 7)^2 +
      3027600*(w 7)^2 +
      965941*w 1^2 + 36829162*w 1*w 2 + 2445162*w 1*w 4 + 2445162*w 1*w 7 + 1718581*w 2^2 +
      3237162*w 2*w 4 + 3237162*w 2*w 7 + 1046181*w 4^2 + 1698762*w 4*w 7 + 639381*w 7^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (3600000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h3, h5, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2378 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 = 0) (h4 : w 4 = 0)
    (h5 : w 5 = 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 3/10, 0, 0, 0, 3/10, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h2, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(195*w 1 - 61*w 2 - 61*w 6 + 186*w 7)^2 +
      1200*(186*w 2 - 173*w 6 - 3*w 7)^2 +
      1200*(67*w 6 - 17*w 7)^2 +
      4036800*(w 7)^2 +
      2453527*w 1^2 + 4715054*w 1*w 2 + 4715054*w 1*w 6 + 9119054*w 1*w 7 + 2103127*w 2^2 +
      4463854*w 2*w 6 + 4736654*w 2*w 7 + 2316727*w 6^2 + 4885454*w 6*w 7 + 2173927*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h3, h4, h5]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq
end Erdos837.Split.Certificate
