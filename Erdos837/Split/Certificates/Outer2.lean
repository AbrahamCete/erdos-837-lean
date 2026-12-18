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


theorem outer_on_24578 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h5 : w 5 = 0)
    (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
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
  have n4 := hm.wt.1 4
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      120000*(20*w 1 - 6*w 3 - 15*w 4 + 19*w 6 - 15*w 7)^2 +
      120000*(19*w 3 - 11*w 4 - 11*w 7)^2 +
      120000*(7*w 4 - 3*w 6 + 4*w 7)^2 +
      120000*(5*w 6 - w 7)^2 +
      3000000*(w 7)^2 +
      83527*w 1^2 + 4967054*w 1*w 3 + 48167054*w 1*w 4 + 4967054*w 1*w 6 + 8167054*w 1*w 7 +
      443527*w 3^2 + 4727054*w 3*w 4 + 3527054*w 3*w 6 + 4727054*w 3*w 7 + 683527*w 4^2 +
      9607054*w 4*w 6 + 6407054*w 4*w 7 + 683527*w 6^2 + 8647054*w 6*w 7 + 1523527*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h2, h5]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_34678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 = 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 1/10, 1/10, 0, 1/10, 3/10, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h2, h3, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(199*w 2 + 116*w 3 + 116*w 5 - 135*w 6 - 51*w 7)^2 +
      1200*(162*w 3 + 60*w 5 - 70*w 6 - 27*w 7)^2 +
      1200*(151*w 5 - 47*w 6 - 18*w 7)^2 +
      4800*(60*w 6 - 83*w 7)^2 +
      10156800*(w 7)^2 +
      562327*w 2^2 + 765454*w 2*w 3 + 765454*w 2*w 5 + 643054*w 2*w 6 + 524654*w 2*w 7 +
      443527*w 3^2 + 544654*w 3*w 5 + 967054*w 3*w 6 + 863054*w 3*w 7 + 255127*w 5^2 +
      863854*w 5*w 6 + 776654*w 5*w 7 + 402727*w 6^2 + 884654*w 6*w 7 + 474727*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h1, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_45678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 1/5, 1/5, 1/5, 1/5, 1/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      12*(2001*w 3 - 1331*w 4 + 335*w 5 - 1331*w 6 + 335*w 7)^2 +
      12*(1494*w 4 - 1484*w 5 - 737*w 6 + 747*w 7)^2 +
      12*(1299*w 5 + 17*w 6 - 1283*w 7)^2 +
      108*(433*w 6 - 422*w 7)^2 +
      1009200*(w 7)^2 +
      35515*w 3^2 + 86998*w 3*w 4 + 79014*w 3*w 5 + 86998*w 3*w 6 + 79014*w 3*w 7 + 40363*w 4^2 +
      78598*w 4*w 5 + 75462*w 4*w 6 + 83862*w 4*w 7 + 60943*w 5^2 + 89310*w 5*w 6 + 77614*w 5*w 7 +
      54487*w 6^2 + 73510*w 6*w 7 + 45379*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h1, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_124578 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h5 : w 5 = 0) (h6 : w 6 ≠ 0)
    (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 2/5, 0, 0, 3/10, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h3, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      120000*(20*w 0 + 19*w 1 - 6*w 3 - 15*w 4 + 19*w 6 - 15*w 7)^2 +
      120000*(6*w 1 - w 3 - 2*w 4 + 3*w 6 - 2*w 7)^2 +
      120000*(19*w 3 - 11*w 4 - 11*w 7)^2 +
      120000*(6*w 4 - 2*w 6 + 3*w 7)^2 +
      120000*(5*w 6 - w 7)^2 +
      3000000*(w 7)^2 +
      83527*w 0^2 + 4967054*w 0*w 1 + 4967054*w 0*w 3 + 48167054*w 0*w 4 + 4967054*w 0*w 6 +
      8167054*w 0*w 7 + 443527*w 1^2 + 4967054*w 1*w 3 + 47447054*w 1*w 4 + 5207054*w 1*w 6 +
      7447054*w 1*w 7 + 323527*w 3^2 + 4247054*w 3*w 4 + 4247054*w 3*w 6 + 4247054*w 3*w 7 +
      1763527*w 4^2 + 8887054*w 4*w 6 + 7847054*w 4*w 7 + 203527*w 6^2 + 8647054*w 6*w 7 +
      1883527*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h2, h5]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_125678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 = 0) (h5 : w 5 ≠ 0)
    (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![1/5, 0, 0, 0, 0, 3/10, 1/5, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(198*w 0 - 55*w 1 + 29*w 4 - 55*w 5 + 193*w 6 - 55*w 7)^2 +
      1200*(190*w 1 - 49*w 4 - 161*w 5 - w 6 + 185*w 7)^2 +
      1200*(190*w 4 - 90*w 5 - w 7)^2 +
      1200*(47*w 5 - 9*w 6 - 19*w 7)^2 +
      4800*(21*w 6 - 2*w 7)^2 +
      1732800*(w 7)^2 +
      1038727*w 0^2 + 2303054*w 0*w 1 + 2386254*w 0*w 4 + 2303054*w 0*w 5 + 4453454*w 0*w 6 +
      2303054*w 0*w 7 + 1133527*w 1^2 + 2339054*w 1*w 4 + 2323054*w 1*w 5 + 2099054*w 1*w 6 +
      4547054*w 1*w 7 + 873127*w 4^2 + 2101454*w 4*w 5 + 2616654*w 4*w 6 + 2207054*w 4*w 7 +
      977527*w 5^2 + 2271854*w 5*w 6 + 2318254*w 5*w 7 + 1169527*w 6^2 + 2079854*w 6*w 7 +
      1197127*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h2, h3]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_134678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0) (h4 : w 4 = 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 1/10, 1/10, 0, 1/10, 3/10, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h2, h3, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(200*w 0 - 51*w 2 - 134*w 3 - 134*w 5 + 116*w 6 + 33*w 7)^2 +
      1200*(193*w 2 + 85*w 3 + 85*w 5 - 108*w 6 - 44*w 7)^2 +
      1200*(121*w 3 - 17*w 5 - 17*w 6 - 17*w 7)^2 +
      1200*(120*w 5 - 19*w 6 - 19*w 7)^2 +
      4800*(59*w 6 - 82*w 7)^2 +
      11059200*(w 7)^2 +
      83527*w 0^2 + 647054*w 0*w 2 + 487054*w 0*w 3 + 487054*w 0*w 5 + 487054*w 0*w 6 +
      327054*w 0*w 7 + 263527*w 2^2 + 393454*w 2*w 3 + 393454*w 2*w 5 + 391054*w 2*w 6 +
      587054*w 2*w 7 + 297127*w 3^2 + 669454*w 3*w 5 + 441454*w 3*w 6 + 692654*w 3*w 7 +
      239527*w 5^2 + 283054*w 5*w 6 + 534254*w 5*w 7 + 450727*w 6^2 + 459854*w 6*w 7 + 339127*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h1, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_145678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![1/10, 0, 0, 1/10, 1/10, 1/5, 1/5, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      12*(2001*w 0 - 498*w 3 + 335*w 4 - 498*w 5 + 1168*w 6 - 498*w 7)^2 +
      48*(969*w 3 - 644*w 4 + 539*w 5 - 537*w 6 - 321*w 7)^2 +
      12*(1494*w 4 - 741*w 5 - 738*w 6 + 8*w 7)^2 +
      12*(1430*w 5 + 137*w 6 - 1547*w 7)^2 +
      48*(480*w 6 - 461*w 7)^2 +
      1190700*(w 7)^2 +
      35515*w 0^2 + 83006*w 0*w 3 + 79014*w 0*w 4 + 83006*w 0*w 5 + 75022*w 0*w 6 + 83006*w 0*w 7 +
      37351*w 3^2 + 78430*w 3*w 4 + 75022*w 3*w 5 + 80878*w 3*w 6 + 75662*w 3*w 7 + 45067*w 4^2 +
      63406*w 4*w 5 + 38574*w 4*w 6 + 38622*w 4*w 7 + 34699*w 5^2 + 87086*w 5*w 6 + 60094*w 5*w 7 +
      50971*w 6^2 + 49910*w 6*w 7 + 50527*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h1, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_234568 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0)
    (h6 : w 6 = 0) (h7 : w 7 ≠ 0)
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
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3600*(130*w 1 + 129*w 2 - 79*w 3 - 79*w 4 + 129*w 5 - 79*w 7)^2 +
      3600*(28*w 2 - 3*w 3 - 6*w 4 + 11*w 5 - 6*w 7)^2 +
      3600*(158*w 3 + w 4 - 9*w 5 + w 7)^2 +
      3600*(183*w 4 - w 5 - 181*w 7)^2 +
      3600*(25*w 5 - 8*w 7)^2 +
      2822400*(w 7)^2 +
      965941*w 1^2 + 36829162*w 1*w 2 + 2445162*w 1*w 3 + 2445162*w 1*w 4 + 36829162*w 1*w 5 +
      2445162*w 1*w 7 + 1520581*w 2^2 + 122481162*w 2*w 3 + 3085962*w 2*w 4 + 6468362*w 2*w 5 +
      3085962*w 2*w 7 + 31880181*w 3^2 + 2298762*w 3*w 4 + 12352362*w 3*w 5 + 2298762*w 3*w 7 +
      1089381*w 4^2 + 3733962*w 4*w 5 + 1785162*w 4*w 7 + 1362181*w 5^2 + 2553162*w 5*w 7 +
      657381*w 7^2 := by positivity
  have hq : majorant rough y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (3600000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [majorant, rough, shiftArg, X, V, C, outerD, W, y, h0, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq
end Erdos837.Split.Certificate
