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


theorem armB_on_12467 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 = 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![1/10, 1/10, 0, 1/10, 0, 3/10, 2/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h3, h5, h6]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      60*(199*w 0 + 116*w 1 + 116*w 3 - 135*w 5 - 52*w 6)^2 +
      60*(162*w 1 + 60*w 3 - 70*w 5 - 27*w 6)^2 +
      60*(151*w 3 - 47*w 5 - 18*w 6)^2 +
      240*(60*w 5 - 83*w 6)^2 +
      507840*(w 6)^2 +
      27191*w 0^2 + 36422*w 0*w 1 + 36422*w 0*w 3 + 30302*w 0*w 5 + 48262*w 0*w 6 + 21251*w 1^2 +
      25382*w 1*w 3 + 46502*w 1*w 5 + 55222*w 1*w 6 + 11831*w 3^2 + 41342*w 3*w 5 + 50902*w 3*w 6 +
      19211*w 5^2 + 26182*w 5*w 6 + 16631*w 6^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (60000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y, h2, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armB_on_14567 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![1/5, 0, 0, 1/5, 1/5, 1/5, 1/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h3, h4, h5, h6]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      3*(2001*w 0 + 335*w 3 - 1332*w 4 + 335*w 5 - 1332*w 6)^2 +
      3*(1973*w 3 - 1125*w 4 - 1407*w 5 + 565*w 6)^2 +
      12*(491*w 4 - 238*w 5 - 238*w 6)^2 +
      3*(1297*w 5 - 1272*w 6)^2 +
      198147*(w 6)^2 +
      4252*w 0^2 + 10500*w 0*w 3 + 24502*w 0*w 4 + 10500*w 0*w 5 + 24502*w 0*w 6 + 1393*w 3^2 +
      27580*w 3*w 4 + 15226*w 3*w 5 + 21360*w 3*w 6 + 3736*w 4^2 + 17172*w 4*w 5 + 5508*w 4*w 6 +
      14278*w 5^2 + 18808*w 5*w 6 + 4081*w 6^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (300000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y, h1, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armB_on_123456 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 = 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![1/10, 1/5, 1/10, 1/5, 1/5, 1/5, 0]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h2, h3, h4, h5]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have le : (0 : ℝ) ≤
      6000*(19*w 0 - 16*w 3 + w 4 + 4*w 5)^2 +
      6000*(19*w 1 - 16*w 2 + 2*w 3 - 7*w 4 + 2*w 5)^2 +
      6000*(10*w 2 + 3*w 3 - 9*w 4 + 10*w 5)^2 +
      24000*(5*w 3 - 4*w 4 + 3*w 5)^2 +
      6000*(13*w 4 - 12*w 5)^2 +
      384000*(w 5)^2 +
      237251*w 0^2 + 806502*w 0*w 1 + 806502*w 0*w 2 + 454502*w 0*w 3 + 578502*w 0*w 4 +
      1894502*w 0*w 5 + 237251*w 1^2 + 454502*w 1*w 2 + 350502*w 1*w 3 + 402502*w 1*w 4 +
      350502*w 1*w 5 + 267251*w 2^2 + 830502*w 2*w 3 + 542502*w 2*w 4 + 1990502*w 2*w 5 +
      189251*w 3^2 + 450502*w 3*w 4 + 446502*w 3*w 5 + 219251*w 4^2 + 454502*w 4*w 5 + 219251*w 5^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (60000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y, h6]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armB_on_123467 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0) (h4 : w 4 = 0)
    (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![1/10, 0, 1/10, 3/10, 0, 3/10, 1/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h3, h5, h6]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      6000*(20*w 0 - 6*w 1 - 6*w 2 + 15*w 3 - 6*w 5 - 6*w 6)^2 +
      6000*(19*w 1 - 8*w 2 + 7*w 3 + w 5 - 8*w 6)^2 +
      6000*(17*w 2 + 7*w 3 + 11*w 5 - 12*w 6)^2 +
      6000*(7*w 3 + 8*w 5 - 8*w 6)^2 +
      6000*(13*w 5 - 8*w 6)^2 +
      150000*(w 6)^2 +
      3251*w 0^2 + 246502*w 0*w 1 + 246502*w 0*w 2 + 1206502*w 0*w 3 + 246502*w 0*w 5 +
      246502*w 0*w 6 + 21251*w 1^2 + 198502*w 1*w 2 + 290502*w 1*w 3 + 146502*w 1*w 5 +
      198502*w 1*w 6 + 69251*w 2^2 + 1130502*w 2*w 3 + 226502*w 2*w 5 + 54502*w 2*w 6 + 171251*w 3^2 +
      206502*w 3*w 5 + 238502*w 3*w 6 + 57251*w 5^2 + 70502*w 5*w 6 + 21251*w 6^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (60000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y, h4]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armB_on_124567 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 = 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![1/10, 1/10, 0, 1/5, 1/10, 3/10, 1/5]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h3, h4, h5, h6]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      3*(2001*w 0 + 335*w 1 + 335*w 3 - 1331*w 4 + 335*w 5 - 1331*w 6)^2 +
      3*(1973*w 1 + 1128*w 3 - 279*w 4 - 562*w 5 - 279*w 6)^2 +
      3*(1618*w 3 - 1176*w 4 - 293*w 5 - 146*w 6)^2 +
      3*(878*w 4 - 1200*w 5 + 359*w 6)^2 +
      48*(358*w 5 - 347*w 6)^2 +
      226875*(w 6)^2 +
      4252*w 0^2 + 10500*w 0*w 1 + 10500*w 0*w 3 + 12496*w 0*w 4 + 10500*w 0*w 5 + 12496*w 0*w 6 +
      1393*w 1^2 + 5896*w 1*w 3 + 10622*w 1*w 4 + 12116*w 1*w 5 + 10622*w 1*w 6 + 8656*w 3^2 +
      12700*w 3*w 4 + 7220*w 3*w 5 + 13460*w 3*w 6 + 6469*w 4^2 + 21224*w 4*w 5 + 14710*w 4*w 6 +
      2629*w 5^2 + 20860*w 5*w 6 + 10951*w 6^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (300000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y, h2]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armB_on_134567 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 = 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![1/5, 0, 1/10, 1/10, 1/10, 1/5, 3/10]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h2, h3, h4, h5, h6]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      3*(2001*w 0 + 335*w 2 + 1168*w 3 - 1331*w 4 - 1331*w 5 - 498*w 6)^2 +
      3*(1973*w 2 - 704*w 3 - 279*w 4 + 566*w 5 + 424*w 6)^2 +
      3*(1464*w 3 - 891*w 4 - 486*w 5 - 80*w 6)^2 +
      3*(1165*w 4 + 248*w 5 - 1384*w 6)^2 +
      75*(254*w 5 - 251*w 6)^2 +
      233523*(w 6)^2 +
      4252*w 0^2 + 10500*w 0*w 2 + 9502*w 0*w 3 + 12496*w 0*w 4 + 12496*w 0*w 5 + 11498*w 0*w 6 +
      1393*w 2^2 + 18782*w 2*w 3 + 10622*w 2*w 4 + 7512*w 2*w 5 + 14178*w 2*w 6 + 6847*w 3^2 +
      8206*w 3*w 4 + 19966*w 3*w 5 + 16190*w 3*w 6 + 14731*w 4^2 + 18952*w 4*w 5 + 11738*w 4*w 6 +
      8704*w 5^2 + 4790*w 5*w 6 + 8749*w 6^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (300000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y, h1]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq

theorem armB_on_1234567 {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w)
    (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (h3 : w 3 ≠ 0)
    (h4 : w 4 ≠ 0) (h5 : w 5 ≠ 0) (h6 : w 6 ≠ 0)
    : armB w ≤ 0.2403251/6 := by
  let y : Vec 7 := ![423/2500, 369/10000, 291/10000, 179/1000, 787/5000, 1087/5000, 211/1000]
  have hy : ∑ i, y i = 1 := by norm_num [Fin.sum_univ_seven,y]
  have hz : ∀ i, w i = 0 → y i = 0 := by
    intro i; fin_cases i <;> norm_num [y, h0, h1, h2, h3, h4, h5, h6]
  refine (hm.compare continuous_const (by norm_num) armB_polar y hy hz).trans ?_
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  have n0 := hm.wt.1 0
  have n1 := hm.wt.1 1
  have n2 := hm.wt.1 2
  have n3 := hm.wt.1 3
  have n4 := hm.wt.1 4
  have n5 := hm.wt.1 5
  have n6 := hm.wt.1 6
  have le : (0 : ℝ) ≤
      3*(20013540*w 0 + 5106965*w 1 + 1909130*w 2 + 3832828*w 3 - 12464472*w 4 + 18744*w 5 - 11198662*w 6)^2 +
      3*(19350987*w 1 - 8778608*w 2 + 2608015*w 3 + 2757693*w 4 - 11035816*w 5 + 4929962*w 6)^2 +
      3*(17883877*w 2 + 165093*w 3 + 1978326*w 4 + 1209296*w 5 - 5338158*w 6)^2 +
      3*(19468493*w 3 - 10454640*w 4 - 9499868*w 5 + 1060939*w 6)^2 +
      3*(11151708*w 4 - 2720175*w 5 - 5513648*w 6)^2 +
      3*(13403095*w 5 - 13813181*w 6)^2 +
      4280398587*(w 6)^2 +
      150005200*w 0^2 + 310163400*w 0*w 1 + 302278800*w 0*w 2 + 261053280*w 0*w 3 +
      253705280*w 0*w 4 + 197237440*w 0*w 5 + 219300880*w 0*w 6 + 131843818*w 1^2 +
      215173876*w 1*w 2 + 303153050*w 1*w 3 + 245126934*w 1*w 4 + 241990592*w 1*w 5 +
      265850016*w 1*w 6 + 123022921*w 2^2 + 229107514*w 2*w 3 + 186464812*w 2*w 4 +
      270335360*w 2*w 5 + 199093132*w 2*w 6 + 135677479*w 3^2 + 302763738*w 3*w 4 +
      190949624*w 3*w 5 + 236726838*w 3*w 6 + 113409481*w 4^2 + 253191240*w 4*w 5 +
      283682732*w 4*w 6 + 152301754*w 5^2 + 267354810*w 5*w 6 + 133862299*w 6^2 := by positivity
  have hq : armBD y w ≤ (0.2403251/6) * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := (30000000000000000 : ℝ)) _ (by norm_num)
    exact le.trans_eq (by norm_num [armBD, y]; ring)
  rw [hs,one_pow,mul_one] at hq
  exact hq
end Erdos837.Split.Certificate
