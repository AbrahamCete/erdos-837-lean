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


theorem outer_on_234678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0) (h4 : w 4 = 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 1/10, 1/5, 0, 1/10, 3/10, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h2, h3, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(199*w 1 - 51*w 2 - 51*w 3 - 51*w 5 + 32*w 6 + 32*w 7)^2 +
      1200*(193*w 2 + 106*w 3 + 20*w 5 - 45*w 6 - 45*w 7)^2 +
      1200*(161*w 3 + 114*w 5 - 24*w 6 - 24*w 7)^2 +
      4800*(77*w 5 - 16*w 6 - 16*w 7)^2 +
      1200*(187*w 6 - 169*w 7)^2 +
      8068800*(w 7)^2 +
      562327*w 1^2 + 524654*w 1*w 2 + 524654*w 1*w 3 + 524654*w 1*w 5 + 883854*w 1*w 6 +
      883854*w 1*w 7 + 263527*w 2^2 + 825454*w 2*w 3 + 660654*w 2*w 5 + 927854*w 2*w 6 +
      927854*w 2*w 7 + 373927*w 3^2 + 787054*w 3*w 5 + 805454*w 3*w 6 + 805454*w 3*w 7 +
      427927*w 5^2 + 637454*w 5*w 6 + 637454*w 5*w 7 + 541927*w 6^2 + 856654*w 6*w 7 + 162727*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_245678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 0, 1/5, 1/5, 1/5, 1/5, 1/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      12*(2000*w 1 + 331*w 3 + 331*w 4 + 334*w 5 + 334*w 6 - 1332*w 7)^2 +
      12*(1973*w 3 - 1407*w 4 + 282*w 5 - 1407*w 6 + 562*w 7)^2 +
      12*(1383*w 4 - 1721*w 5 - 1030*w 6 + 1374*w 7)^2 +
      12*(921*w 5 - 887*w 6 - 16*w 7)^2 +
      12*(248*w 6 - 113*w 7)^2 +
      112908*(w 7)^2 +
      83527*w 1^2 + 279054*w 1*w 3 + 279054*w 1*w 4 + 135054*w 1*w 5 + 135054*w 1*w 6 +
      103054*w 1*w 7 + 56047*w 3^2 + 161854*w 3*w 4 + 160494*w 3*w 5 + 138022*w 3*w 6 +
      136638*w 3*w 7 + 60739*w 4^2 + 159766*w 4*w 5 + 189942*w 4*w 6 + 120270*w 4*w 7 + 69583*w 5^2 +
      75414*w 5*w 6 + 146110*w 5*w 7 + 78991*w 6^2 + 119230*w 6*w 7 + 78991*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_345678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 1/10, 1/10, 1/10, 1/5, 1/5, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h2, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      12*(2001*w 2 + 335*w 3 - 498*w 4 + 1168*w 5 - 498*w 6 - 498*w 7)^2 +
      12*(1973*w 3 - 1265*w 4 + 142*w 5 - 1265*w 6 + 425*w 7)^2 +
      12*(1468*w 4 - 1296*w 5 + 333*w 6 - 481*w 7)^2 +
      48*(485*w 5 + 101*w 6 - 566*w 7)^2 +
      48*(708*w 6 - 701*w 7)^2 +
      1190700*(w 7)^2 +
      35515*w 2^2 + 79014*w 2*w 3 + 83006*w 2*w 4 + 75022*w 2*w 5 + 83006*w 2*w 6 + 83006*w 2*w 7 +
      24079*w 3^2 + 71254*w 3*w 4 + 52350*w 3*w 5 + 71254*w 3*w 6 + 46374*w 3*w 7 + 44491*w 4^2 +
      98782*w 4*w 5 + 77302*w 4*w 6 + 64550*w 4*w 7 + 24679*w 5^2 + 93182*w 5*w 6 + 70526*w 5*w 7 +
      23791*w 6^2 + 95614*w 6*w 7 + 8611*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0, h1]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1234678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0) (h4 : w 4 = 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![4/25, 0, 3/25, 3/25, 0, 3/25, 21/100, 27/100]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h3, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      1200*(175*w 0 + 41*w 1 - 75*w 2 - 62*w 3 - 58*w 5 + 89*w 6 - 21*w 7)^2 +
      1200*(177*w 1 - 3*w 2 - 41*w 3 - 127*w 5 - 37*w 6 + 101*w 7)^2 +
      1200*(182*w 2 + 78*w 3 + 78*w 5 - 143*w 6 + 14*w 7)^2 +
      1200*(165*w 3 + 24*w 5 + 55*w 6 - 127*w 7)^2 +
      1200*(112*w 5 + 38*w 6 - 81*w 7)^2 +
      19200*(17*w 6 - 13*w 7)^2 +
      3244800*(w 7)^2 +
      11333527*w 0^2 + 30947054*w 0*w 1 + 43667054*w 0*w 2 + 14207054*w 0*w 3 + 12527054*w 0*w 5 +
      10787054*w 0*w 6 + 8987054*w 0*w 7 + 8471527*w 1^2 + 20821454*w 1*w 2 + 11684654*w 1*w 3 +
      7823854*w 1*w 5 + 7127054*w 1*w 6 + 7328654*w 1*w 7 + 1573927*w 2^2 + 2641454*w 2*w 3 +
      2742254*w 2*w 5 + 2383054*w 2*w 6 + 2999054*w 2*w 7 + 1482727*w 3^2 + 2934254*w 3*w 5 +
      2759054*w 3*w 6 + 2651854*w 3*w 7 + 1647127*w 5^2 + 2665454*w 5*w 6 + 2495854*w 5*w 7 +
      1485127*w 6^2 + 3063854*w 6*w 7 + 1360327*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (1200000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1245678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![1/50, 0, 0, 4/25, 9/50, 21/100, 1/5, 23/100]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3*(20015*w 0 + 2528*w 1 + 862*w 3 + 3360*w 4 + 862*w 5 + 5026*w 6 - 10796*w 7)^2 +
      3*(19855*w 1 + 759*w 3 + 441*w 4 + 1599*w 5 + 1908*w 6 - 6990*w 7)^2 +
      3*(19982*w 3 - 14312*w 4 + 4936*w 5 - 14439*w 6 + 2429*w 7)^2 +
      3*(13575*w 4 - 13434*w 5 - 9119*w 6 + 9188*w 7)^2 +
      3*(13873*w 5 - 2981*w 6 - 9670*w 7)^2 +
      3*(8435*w 6 - 6929*w 7)^2 +
      10013787*(w 7)^2 +
      287500*w 0^2 + 588830*w 0*w 1 + 658770*w 0*w 3 + 673950*w 0*w 4 + 658770*w 0*w 5 +
      604010*w 0*w 6 + 667990*w 0*w 7 + 252748*w 1^2 + 681864*w 1*w 3 + 675540*w 1*w 4 +
      612664*w 1*w 5 + 641942*w 1*w 6 + 648778*w 1*w 7 + 289828*w 3^2 + 684420*w 3*w 4 +
      649328*w 3*w 5 + 613434*w 3*w 6 + 628054*w 3*w 7 + 294025*w 4^2 + 630968*w 4*w 5 +
      640364*w 4*w 6 + 539738*w 4*w 7 + 298897*w 5^2 + 606552*w 5*w 6 + 639070*w 5*w 7 +
      355351*w 6^2 + 627334*w 6*w 7 + 315262*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_1345678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![3/100, 0, 3/100, 4/25, 4/25, 19/100, 1/5, 23/100]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inl h1)).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3*(20015*w 0 + 3360*w 2 + 862*w 3 + 3360*w 4 + 862*w 5 + 4193*w 6 - 9131*w 7)^2 +
      3*(19731*w 2 + 4106*w 3 + 302*w 4 + 6641*w 5 - 2374*w 6 - 8552*w 7)^2 +
      3*(19570*w 3 - 12956*w 4 + 2857*w 5 - 12431*w 6 + 3078*w 7)^2 +
      3*(14878*w 4 - 14606*w 5 - 6084*w 6 + 7197*w 7)^2 +
      3*(11586*w 5 - 2067*w 6 - 7633*w 7)^2 +
      3*(13474*w 6 - 11021*w 7)^2 +
      9303363*(w 7)^2 +
      287500*w 0^2 + 673950*w 0*w 2 + 658770*w 0*w 3 + 673950*w 0*w 4 + 658770*w 0*w 5 +
      638980*w 0*w 6 + 718140*w 0*w 7 + 282292*w 2^2 + 705514*w 2*w 3 + 686178*w 2*w 4 +
      597004*w 2*w 5 + 693834*w 2*w 6 + 694382*w 2*w 7 + 326635*w 3^2 + 651878*w 3*w 4 +
      641470*w 3*w 5 + 624038*w 3*w 6 + 670194*w 3*w 7 + 307303*w 4^2 + 705098*w 4*w 5 +
      717454*w 4*w 6 + 563146*w 4*w 7 + 351157*w 5^2 + 688908*w 5*w 6 + 733718*w 5*w 7 +
      338854*w 6^2 + 691614*w 6*w 7 + 261148*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h1]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem outer_on_2345678 {d p r b : ℝ} {w : Vec 8} (hm : TopPeak d p r b w)
    (hl : LineData d p r b) (hcut : C w < 0.95)
    (h0 : w 0 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : selector (line d p r b 0) (r*b) w ≤ W := by
  let y : Vec 8 := ![0, 0, 1/50, 9/50, 17/100, 19/100, 21/100, 23/100]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h2, h3, h4, h5, h6, h7]
  have h := hm.compare C_continuous hcut (selector_polar _ _) y hy hz
  refine h.trans ((neutral hl (by norm_num [C,y]) (Or.inr (by norm_num [shiftArg,V,X,y]))).trans ?_)
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3*(20014*w 1 + 2526*w 2 + 861*w 3 + 861*w 4 + 2526*w 5 + 2526*w 6 - 9132*w 7)^2 +
      12*(9927*w 2 + 2058*w 3 + 379*w 4 + 2372*w 5 + 273*w 6 - 5281*w 7)^2 +
      3*(19567*w 3 - 13797*w 4 + 3179*w 5 - 13825*w 6 + 5208*w 7)^2 +
      3*(14453*w 4 - 16930*w 5 - 6419*w 6 + 9568*w 7)^2 +
      3*(8658*w 5 - 6522*w 6 - 1637*w 7)^2 +
      3*(10909*w 6 - 8971*w 7)^2 +
      11407500*(w 7)^2 +
      407587*w 1^2 + 844166*w 1*w 2 + 784026*w 1*w 3 + 784026*w 1*w 4 + 844166*w 1*w 5 +
      844166*w 1*w 6 + 783438*w 1*w 7 + 402199*w 2^2 + 812650*w 2*w 3 + 831042*w 2*w 4 +
      768038*w 2*w 5 + 850590*w 2*w 6 + 768630*w 2*w 7 + 437377*w 3^2 + 804250*w 3*w 4 +
      748252*w 3*w 5 + 725668*w 3*w 6 + 761798*w 3*w 7 + 401266*w 4^2 + 851040*w 4*w 5 +
      825518*w 4*w 6 + 799070*w 4*w 7 + 353824*w 5^2 + 811836*w 5*w 6 + 836634*w 5*w 7 +
      420946*w 6^2 + 816356*w 6*w 7 + 347377*w 7^2 := by positivity
  have hq : outerD y w ≤ (W) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [outerD, W, y, h0]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq
end Erdos837.Split.Certificate
