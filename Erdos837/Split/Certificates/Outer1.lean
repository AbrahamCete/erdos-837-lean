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


theorem outer_on_2456 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 = 0) (h7 : w 7 = 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 3/10, 0, 1/5, 1/5, 3/10, 0, 0]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h3, h4, h5]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((positive_child hl (by norm_num [C,y])).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have le : (0 : ℝ) ≤
      3000000*(w 1)^2 +
      480000*(9*w 3 - 5*w 4)^2 +
      27000000*(w 4)^2 +
      4320000*(w 5)^2 +
      3861207*w 1^2 + 96167054*w 1*w 3 + 96167054*w 1*w 4 + 30703054*w 1*w 5 + 9203527*w 3^2 +
      19367054*w 3*w 4 + 16167054*w 3*w 5 + 9083527*w 4^2 + 16167054*w 4*w 5 + 3763527*w 5^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h2, h6, h7]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2457 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 = 0) (h6 : w 6 ≠ 0) (h7 : w 7 = 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 2/5, 3/10, 0, 3/10, 0]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h3, h4, h6]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      120000*(11*w 1 + 2*w 3 - w 4 - w 6)^2 +
      120000*(19*w 3 - 6*w 4 - 6*w 6)^2 +
      120000*(19*w 4 - 17*w 6)^2 +
      5880000*(w 6)^2 +
      33563527*w 1^2 + 90887054*w 1*w 3 + 98807054*w 1*w 4 + 98807054*w 1*w 6 + 4283527*w 3^2 +
      4007054*w 3*w 4 + 4007054*w 3*w 6 + 323527*w 4^2 + 4807054*w 4*w 6 + 3083527*w 6^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h2, h5, h7]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2478 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 = 0)
    (h5 : w 5 = 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 2/5, 0, 0, 3/10, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h3, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      120000*(20*w 1 - 6*w 3 + 19*w 6 - 15*w 7)^2 +
      120000*(19*w 3 - 11*w 7)^2 +
      1080000*(2*w 6 - w 7)^2 +
      4320000*(w 7)^2 +
      83527*w 1^2 + 4967054*w 1*w 3 + 4967054*w 1*w 6 + 8167054*w 1*w 7 + 443527*w 3^2 +
      3527054*w 3*w 6 + 4727054*w 3*w 7 + 443527*w 6^2 + 8887054*w 6*w 7 + 1163527*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h2, h4, h5]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2568 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 1/5, 0, 0, 3/10, 1/5, 0, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h4, h5, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((positive_child hl (by norm_num [C,y])).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3600*(130*w 1 - 79*w 4 + 129*w 5 - 79*w 7)^2 +
      3600*(183*w 4 - w 5 - 180*w 7)^2 +
      3600*(27*w 5 - 13*w 7)^2 +
      3027600*(w 7)^2 +
      965941*w 1^2 + 2445162*w 1*w 4 + 36829162*w 1*w 5 + 2445162*w 1*w 7 + 1222581*w 4^2 +
      3193962*w 4*w 5 + 733962*w 4*w 7 + 1714981*w 5^2 + 3107562*w 5*w 7 + 1506981*w 7^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (3600000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h2, h3, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 = 0) (h3 : w 3 = 0) (h4 : w 4 = 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 0, 0, 3/10, 3/10, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(195*w 1 - 61*w 5 - 61*w 6 + 186*w 7)^2 +
      1200*(186*w 5 - 173*w 6 - 3*w 7)^2 +
      1200*(67*w 6 - 17*w 7)^2 +
      4036800*(w 7)^2 +
      2453527*w 1^2 + 4715054*w 1*w 5 + 4715054*w 1*w 6 + 9119054*w 1*w 7 + 2103127*w 5^2 +
      4463854*w 5*w 6 + 4736654*w 5*w 7 + 2316727*w 6^2 + 4885454*w 6*w 7 + 2173927*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h2, h3, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_15678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 = 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![1/10, 0, 0, 0, 1/10, 3/10, 1/10, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(199*w 0 + 116*w 4 - 135*w 5 + 116*w 6 - 51*w 7)^2 +
      1200*(162*w 4 - 70*w 5 + 60*w 6 - 27*w 7)^2 +
      1200*(129*w 5 - 55*w 6 - 148*w 7)^2 +
      4800*(70*w 6 - 39*w 7)^2 +
      10156800*(w 7)^2 +
      562327*w 0^2 + 765454*w 0*w 4 + 643054*w 0*w 5 + 765454*w 0*w 6 + 524654*w 0*w 7 +
      443527*w 4^2 + 967054*w 4*w 5 + 544654*w 4*w 6 + 863054*w 4*w 7 + 364327*w 5^2 +
      859054*w 5*w 6 + 927854*w 5*w 7 + 466327*w 6^2 + 925454*w 6*w 7 + 345127*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h1, h2, h3]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_24567 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 = 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 2/5, 3/10, 1/10, 1/5, 0]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h3, h4, h5, h6]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      1200*(127*w 1 + 50*w 3 + 57*w 4 - 89*w 5 - 89*w 6)^2 +
      10800*(63*w 3 - 26*w 4 - 13*w 5 - 13*w 6)^2 +
      4800*(85*w 4 - 78*w 5 - 78*w 6)^2 +
      1200*(66*w 5 + 37*w 6)^2 +
      3630000*(w 6)^2 +
      28728727*w 1^2 + 80927054*w 1*w 3 + 78793454*w 1*w 4 + 43294254*w 1*w 5 + 83294254*w 1*w 6 +
      2218327*w 3^2 + 4707854*w 3*w 4 + 4537454*w 3*w 5 + 4537454*w 3*w 6 + 2203927*w 4^2 +
      4689454*w 4*w 5 + 4689454*w 4*w 6 + 2322727*w 5^2 + 9239054*w 5*w 6 + 2277127*w 6^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h2, h7]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_24568 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 1/5, 0, 0, 3/10, 1/5, 0, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h4, h5, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((positive_child hl (by norm_num [C,y])).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3600*(130*w 1 - 79*w 3 - 79*w 4 + 129*w 5 - 79*w 7)^2 +
      3600*(172*w 3 + w 4 - 7*w 5 + w 7)^2 +
      3600*(183*w 4 - w 5 - 180*w 7)^2 +
      3600*(25*w 5 - 14*w 7)^2 +
      3027600*(w 7)^2 +
      965941*w 1^2 + 2445162*w 1*w 3 + 2445162*w 1*w 4 + 36829162*w 1*w 5 + 2445162*w 1*w 7 +
      15280581*w 3^2 + 2327562*w 3*w 4 + 10545162*w 3*w 5 + 2327562*w 3*w 7 + 1218981*w 4^2 +
      3244362*w 4*w 5 + 726762*w 4*w 7 + 1912981*w 5^2 + 3150762*w 5*w 7 + 1406181*w 7^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (3600000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h2, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq
end Erdos837.Split.Certificate
