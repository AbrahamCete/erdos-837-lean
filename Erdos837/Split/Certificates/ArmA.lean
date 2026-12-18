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


theorem armA_on_125678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![7/50, 7/50, 0, 0, 7/50, 1/5, 1/5, 9/50]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      15*(188*w 0 + 42*w 1 + 42*w 4 + 28*w 5 + 28*w 6 - 167*w 7)^2 +
      15*(182*w 1 + 54*w 4 + 3*w 5 - 161*w 6 + 48*w 7)^2 +
      15*(174*w 4 - 170*w 5 + 53*w 6 + 35*w 7)^2 +
      15*(76*w 5 - 35*w 6 - 11*w 7)^2 +
      15*(67*w 6 - 19*w 7)^2 +
      50460*(w 7)^2 +
      26088*w 0^2 + 175616*w 0*w 1 + 175616*w 0*w 4 + 54576*w 0*w 5 + 54576*w 0*w 6 + 54376*w 0*w 7 +
      32928*w 1^2 + 64736*w 1*w 4 + 60836*w 1*w 5 + 56276*w 1*w 6 + 60836*w 1*w 7 + 31908*w 4^2 +
      59756*w 4*w 5 + 61376*w 4*w 6 + 62456*w 4*w 7 + 24213*w 5^2 + 53566*w 5*w 6 + 52036*w 5*w 7 +
      27828*w 6^2 + 55606*w 6*w 7 + 27288*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (15000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h2, h3]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_135678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![3/20, 0, 3/20, 0, 19/100, 19/100, 3/20, 17/100]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n2 := hm.wt.1 2
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3*(192568*w 0 + 28123*w 2 + 62743*w 4 + 45433*w 5 + 45433*w 6 - 101701*w 7)^2 +
      3*(190503*w 2 - 94569*w 4 + 56716*w 5 + 21721*w 6 + 43442*w 7)^2 +
      3*(155571*w 4 - 88308*w 5 + 29691*w 6 - 58463*w 7)^2 +
      3*(154930*w 5 - 130759*w 6 - 145810*w 7)^2 +
      3*(128712*w 6 - 12205*w 7)^2 +
      73359075*(w 7)^2 +
      2296128*w 0^2 + 5660816*w 0*w 2 + 5435856*w 0*w 4 + 5548336*w 0*w 5 + 5548336*w 0*w 6 +
      5349008*w 0*w 7 + 2711586*w 2^2 + 6140908*w 2*w 4 + 5517558*w 2*w 5 + 5432468*w 2*w 6 +
      5035382*w 2*w 7 + 2652447*w 4^2 + 6019318*w 4*w 5 + 6031814*w 4*w 6 + 5838284*w 4*w 7 +
      2190273*w 5^2 + 5353838*w 5*w 6 + 5106542*w 5*w 7 + 2970492*w 6^2 + 5777724*w 6*w 7 +
      3017148*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (3000000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h1, h3]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_245678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![0, 17/100, 0, 17/100, 17/100, 17/100, 17/100, 3/20]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h3, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3*(19253*w 1 - 10183*w 3 + 4537*w 4 - 10179*w 5 - 8448*w 6 + 4537*w 7)^2 +
      3*(16340*w 3 - 7127*w 4 - 1155*w 5 + 2114*w 6 - 9167*w 7)^2 +
      12*(8650*w 4 - 3604*w 5 + 4068*w 6 - 8147*w 7)^2 +
      3*(14622*w 5 - 15107*w 6 + 377*w 7)^2 +
      1452*(30*w 6 - w 7)^2 +
      1248075*(w 7)^2 +
      461973*w 1^2 + 1311794*w 1*w 3 + 886834*w 1*w 4 + 849722*w 1*w 5 + 888064*w 1*w 6 +
      886834*w 1*w 7 + 428733*w 3^2 + 924706*w 3*w 4 + 16311658*w 3*w 5 + 1579536*w 3*w 6 +
      926306*w 3*w 7 + 490506*w 4^2 + 885028*w 4*w 5 + 845524*w 4*w 6 + 803732*w 4*w 7 +
      383358*w 5^2 + 921920*w 5*w 6 + 799552*w 5*w 7 + 428265*w 6^2 + 904742*w 6*w 7 + 482004*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h0, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_1235678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 = 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![1/5, 1/10, 1/10, 0, 1/10, 1/5, 1/5, 1/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h2, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      15*(185*w 0 + 67*w 1 + 42*w 2 + w 4 + 83*w 5 + 77*w 6 - 168*w 7)^2 +
      15*(179*w 1 + 60*w 2 + 18*w 4 - 13*w 5 - 103*w 6 - 11*w 7)^2 +
      15*(147*w 2 - 117*w 4 - 16*w 5 + 19*w 6 + 61*w 7)^2 +
      15*(150*w 4 - 100*w 5 + 49*w 6 - 39*w 7)^2 +
      15*(139*w 5 - 114*w 6 - 18*w 7)^2 +
      15*(65*w 6 - 41*w 7)^2 +
      15360*(w 7)^2 +
      42873*w 0^2 + 240646*w 0*w 1 + 379396*w 0*w 2 + 106946*w 0*w 4 + 151846*w 0*w 5 +
      185146*w 0*w 6 + 44896*w 0*w 7 + 8298*w 1^2 + 205876*w 1*w 2 + 13826*w 1*w 4 + 15476*w 1*w 5 +
      10836*w 1*w 6 + 9246*w 1*w 7 + 151653*w 2^2 + 94806*w 2*w 4 + 101876*w 2*w 5 + 117086*w 2*w 6 +
      74966*w 2*w 7 + 8538*w 4^2 + 10866*w 4*w 5 + 11996*w 4*w 6 + 13086*w 4*w 7 + 6723*w 5^2 +
      12096*w 5*w 6 + 13866*w 5*w 7 + 8433*w 6^2 + 7536*w 6*w 7 + 7008*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (15000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h3]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_1245678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0) (h4 : w 4 ≠ 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![0, 167/1000, 0, 167/1000, 167/1000, 167/1000, 167/1000, 33/200]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h3, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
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
      3*(1925*w 0 + 474*w 1 + 479*w 3 + 479*w 4 - 955*w 5 + 490*w 6 - 967*w 7)^2 +
      3*(1866*w 1 - 1120*w 3 + 372*w 4 - 755*w 5 - 1105*w 6 + 739*w 7)^2 +
      3*(1491*w 3 - 1101*w 4 + 356*w 5 - 348*w 6 - 383*w 7)^2 +
      3*(1458*w 4 - 480*w 5 + 490*w 6 - 1437*w 7)^2 +
      3*(1366*w 5 - 1369*w 6 + w 7)^2 +
      3*(101*w 6 - w 7)^2 +
      30000*(w 7)^2 +
      8085*w 0^2 + 75220*w 0*w 1 + 17470*w 0*w 3 + 17470*w 0*w 4 + 80170*w 0*w 5 + 90420*w 0*w 6 +
      18770*w 0*w 7 + 5064*w 1^2 + 27164*w 1*w 3 + 22732*w 1*w 4 + 18920*w 1*w 5 + 27940*w 1*w 6 +
      26224*w 1*w 7 + 4194*w 3^2 + 22660*w 3*w 4 + 36214*w 3*w 5 + 29268*w 3*w 6 + 21476*w 3*w 7 +
      7590*w 4^2 + 30526*w 4*w 5 + 22612*w 4*w 6 + 20408*w 4*w 7 + 9534*w 5^2 + 26822*w 5*w 6 +
      28012*w 5*w 7 + 4887*w 6^2 + 26366*w 6*w 7 + 16350*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (300000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_1345678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![3/20, 0, 1/10, 1/10, 19/100, 13/100, 3/20, 9/50]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h3, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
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
      3*(19255*w 0 - 5847*w 2 - 653*w 3 + 10599*w 4 - 4981*w 5 + 3675*w 6 - 4981*w 7)^2 +
      3*(18346*w 2 - 7253*w 3 - 6392*w 4 + 4995*w 5 + 486*w 6 + 1361*w 7)^2 +
      3*(17825*w 3 + 1757*w 4 + 8625*w 5 - 5048*w 6 - 10619*w 7)^2 +
      3*(14645*w 4 - 7489*w 5 + 8680*w 6 - 6766*w 7)^2 +
      27*(4601*w 5 + 286*w 6 - 4506*w 7)^2 +
      3*(15983*w 6 - 722*w 7)^2 +
      6822192*(w 7)^2 +
      230925*w 0^2 + 495910*w 0*w 2 + 433090*w 0*w 3 + 489530*w 0*w 4 + 446930*w 0*w 5 +
      419250*w 0*w 6 + 446930*w 0*w 7 + 206625*w 2^2 + 464682*w 2*w 3 + 431910*w 2*w 4 +
      418938*w 2*w 5 + 421414*w 2*w 6 + 435122*w 2*w 7 + 206871*w 3^2 + 440676*w 3*w 4 +
      405102*w 3*w 5 + 423998*w 3*w 6 + 406490*w 3*w 7 + 217383*w 4^2 + 455634*w 4*w 5 +
      427538*w 4*w 6 + 424704*w 4*w 7 + 219177*w 5^2 + 460906*w 5*w 6 + 384194*w 5*w 7 +
      219066*w 6^2 + 428402*w 6*w 7 + 287187*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h1]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_2345678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![0, 7/50, 1/20, 7/50, 7/50, 7/50, 19/100, 1/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h1, h2, h3, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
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
      3*(1925*w 1 + 190*w 2 - 501*w 3 + 708*w 4 - 932*w 5 - 1019*w 6 - 156*w 7)^2 +
      3*(1856*w 2 + 340*w 3 + 127*w 4 + 382*w 5 - 417*w 6 - 503*w 7)^2 +
      3*(1827*w 3 - 903*w 4 + 424*w 5 - 454*w 6 - 931*w 7)^2 +
      3*(1541*w 4 - 1168*w 5 + 1127*w 6 - 1597*w 7)^2 +
      12*(535*w 5 - 502*w 6 - 24*w 7)^2 +
      3*(89*w 6 + w 7)^2 +
      25392*(w 7)^2 +
      8085*w 1^2 + 55420*w 1*w 2 + 36470*w 1*w 3 + 72520*w 1*w 4 + 14520*w 1*w 5 + 19370*w 1*w 6 +
      51720*w 1*w 7 + 682452*w 2^2 + 34820*w 2*w 3 + 28528*w 2*w 4 + 58448*w 2*w 5 + 55292*w 2*w 6 +
      29168*w 2*w 7 + 11370*w 3^2 + 17774*w 3*w 4 + 21160*w 3*w 5 + 14234*w 3*w 6 + 12726*w 3*w 7 +
      2511*w 4^2 + 14532*w 4*w 5 + 16372*w 4*w 6 + 17598*w 4*w 7 + 14616*w 5^2 + 6108*w 5*w 6 +
      15292*w 5*w 7 + 11664*w 6^2 + 10814*w 6*w 7 + 9108*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (300000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y, h0]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armA_on_12345678 {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0) (h7 : w 7 ≠ 0)
    : armA w ≤ 0.2224992/6 := by
  let y : Vec 8 := ![371/10000, 1273/10000, 397/10000, 1431/10000, 1523/10000, 1491/10000, 1629/10000, 377/2000]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_eight,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h2, h3, h4, h5, h6, h7]
  refine (hm.compare continuous_const (by norm_num) armA_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have n7 := hm.wt.1 7
  have le : (0 : ℝ) ≤
      3*(19256997*w 0 + 6075641*w 1 - 6309468*w 2 + 2916616*w 3 + 4803376*w 4 - 9442528*w 5 + 2942581*w 6 - 7746175*w 7)^2 +
      3*(18273438*w 1 + 5198766*w 2 - 8166045*w 3 + 2260933*w 4 - 4476369*w 5 - 11476374*w 6 + 4390430*w 7)^2 +
      3*(17435463*w 2 + 5641046*w 3 + 767666*w 4 + 3614828*w 5 - 2175966*w 6 - 9570559*w 7)^2 +
      3*(16242524*w 3 - 9566159*w 4 + 4151234*w 5 - 6127474*w 6 - 2590014*w 7)^2 +
      12*(7914338*w 4 - 3867082*w 5 + 2438579*w 6 - 5448431*w 7)^2 +
      3*(13096400*w 5 - 8696952*w 6 - 2844709*w 7)^2 +
      3*(9421337*w 6 - 8149390*w 7)^2 +
      7622899392*(w 7)^2 +
      199625973*w 0^2 + 396939538*w 0*w 1 + 438085576*w 0*w 2 + 406627088*w 0*w 3 +
      416668768*w 0*w 4 + 400210496*w 0*w 5 + 359064458*w 0*w 6 + 412418850*w 0*w 7 +
      150297825*w 1^2 + 405748880*w 1*w 2 + 431571124*w 1*w 3 + 357029980*w 1*w 4 +
      369882420*w 1*w 5 + 457906346*w 1*w 6 + 368149010*w 1*w 7 + 226829553*w 2^2 +
      421638760*w 2*w 3 + 440495592*w 2*w 4 + 401161116*w 2*w 5 + 469761900*w 2*w 6 +
      395037222*w 2*w 7 + 222905481*w 3^2 + 431506294*w 3*w 4 + 411899634*w 3*w 5 +
      414748516*w 3*w 6 + 370079200*w 3*w 7 + 203874966*w 4^2 + 456754562*w 4*w 5 +
      363142008*w 4*w 6 + 368236340*w 4*w 7 + 223841457*w 5^2 + 451425428*w 5*w 6 +
      310391780*w 5*w 7 + 168305682*w 6^2 + 475407138*w 6*w 7 + 168334527*w 7^2 := by positivity
  have hq : armAD y w ≤ (0.2224992/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armAD, y]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq
end Erdos837.Split.Certificate
