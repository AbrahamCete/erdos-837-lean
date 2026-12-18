import Erdos837.Twin.Sharp
import Erdos837.Twin.Images

/-!
# Decreasing finite values and quantitative digits

Skipping eighteen levels lets every value use the same narrow enclosure.
This only changes the positive constant in the lower gap estimate.
-/

noncomputable section
namespace Erdos837.Twin

def value (a : ℝ) (n : ℕ) := sSup (Scores (chain seed (n+18)) a)

def limit (a : ℝ) := sInf (Set.range (value a))

def digit := value 0

def digitConstant : ℝ := 0.237^3*lowRate^18/10^8

theorem digitConstant_pos : 0 < digitConstant := by unfold digitConstant lowRate; positivity

variable {a m : ℝ}

theorem finite_value (ha : IsValue a) (n : ℕ) :
    IsValue (value a n) ∧ IsGreatest (Scores (chain seed (n+18)) a) (value a n) :=
  finite_scores _ ha

theorem lower_drop (hm : Mode a m) (ha : IsValue a) (n : ℕ) :
    digitConstant*lowRate^n ≤ value a n - value a (n+1) := by
  have he (c : ℝ) (hl : 0.237 ≤ c) (_ : c ≤ 0.255) :
      digitConstant*lowRate^n ≤ c^3*(lowRate^(n+18)/10^8) := by
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.237) hl 3
    have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ lowRate^(n+18)/10^8 by
      unfold lowRate; positivity)
    rw [pow_add] at hh ⊢
    unfold digitConstant
    linarith only [hh]
  obtain ⟨w,hw,hlt⟩ := compare_scores seed_terminal hm (descent seed_terminal (n+18))
    (chain_good seed_terminal (n+18)) he (finite_value ha (n+1)).2.1
  linarith only [hlt,(finite_value ha n).2.2 hw]

theorem strict_drop (hm : Mode a m) (ha : IsValue a) : StrictAnti (value a) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos digitConstant_pos
    (pow_pos (by norm_num [lowRate]) n)) (lower_drop hm ha n))

theorem digit_strict : StrictAnti digit := strict_drop .plain zero_value

theorem digit_value (n : ℕ) : IsValue (digit n) := (finite_value zero_value n).1

theorem digit_lower (n : ℕ) : digitConstant*lowRate^n ≤ digit n - digit (n+1) :=
  lower_drop .plain zero_value n

theorem digit_upper (n : ℕ) : digit n - digit (n+1) ≤ highRate^n := by
  have he (c : ℝ) (hl : 0.237 ≤ c) (hu : c ≤ 0.255) :
      -(highRate^n) ≤ c^3 * (-(highRate^(n+18))) := by
    rw [mul_neg,neg_le_neg_iff]
    have hc : c^3 ≤ 1 := (pow_le_pow_left₀ (by linarith) hu 3).trans (by norm_num)
    have hh : 0 ≤ highRate := by norm_num [highRate]
    apply (mul_le_of_le_one_left (pow_nonneg hh _) hc).trans
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hh _) (pow_le_one₀ hh (by norm_num [highRate]))
  obtain ⟨w,hw,hlt⟩ := compare_scores seed_terminal (n := n+17) .plain
    (reverse_descent seed_terminal (n+18)) (chain_good seed_terminal (n+19)) he
    (finite_value zero_value n).2.1
  unfold digit
  linarith only [hlt,(finite_value zero_value (n+1)).2.2 hw]

theorem digit_bounds (n : ℕ) : lower ≤ digit n ∧ digit n ≤ upper := by
  obtain ⟨y,hy,hl⟩ := plain_lower seed_terminal n
  have hv := (finite_value zero_value n).2
  exact ⟨hl.trans (hv.2 hy), plain_upper seed_terminal hv.1⟩

theorem digit_box (n : ℕ) : A₀ ≤ digit n ∧ digit n ≤ A₁ :=
  ⟨le_trans (by norm_num [A₀,lower]) (digit_bounds n).1,
    (digit_bounds n).2.trans (by norm_num [upper,A₁])⟩

theorem plain_limit :
    lower ≤ limit 0 ∧ limit 0 ≤ upper ∧ RightLimit (limit 0) :=
  decreasing_values digit_value (fun n => (digit_bounds n).1) (fun n => (digit_bounds n).2)
    (fun n => digit_strict n.lt_succ_self)

theorem capped_bounds (k n : ℕ) : F₀ < value (digit k) n ∧ value (digit k) n ≤ F₁ := by
  obtain ⟨ha,hb⟩ := digit_box k
  obtain ⟨w,hw,hl⟩ := capped_trial (chain_good seed_terminal (n+17)) ha
  have hv := (finite_value (digit_value k) n).2
  exact ⟨hl.trans_le (hv.2 hw),capped_upper seed_terminal ha hb hv.1⟩

theorem capped_drop (k : ℕ) : StrictAnti (value (digit k)) :=
  strict_drop (.capped (digit_box k).1 (digit_box k).2) (digit_value k)

theorem capped_limit (k : ℕ) :
    F₀ ≤ limit (digit k) ∧ limit (digit k) ≤ F₁ ∧ RightLimit (limit (digit k)) :=
  decreasing_values (fun n => (finite_value (digit_value k) n).1)
    (fun n => (capped_bounds k n).1.le) (fun n => (capped_bounds k n).2)
    (fun n => capped_drop k n.lt_succ_self)

theorem inf_le (k n : ℕ) : limit (digit k) ≤ value (digit k) n := by
  apply csInf_le _ (Set.mem_range_self n)
  exact ⟨F₀,by rintro _ ⟨i,rfl⟩; exact (capped_bounds k i).1.le⟩

theorem capped_strict : StrictAnti (fun k ↦ limit (digit k)) := by
  intro i j hij
  have hd := digit_strict hij
  have he : limit (digit j) + 0.019^3*(digit i-digit j) ≤ limit (digit i) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    obtain ⟨w,hw,hl⟩ := raise_cap seed_terminal (n := n+17)
      (.capped (digit_box j).1 (digit_box j).2) hd.le (finite_value (digit_value j) n).2.1
    exact (add_le_add_left (inf_le j n) _).trans (hl.trans
      ((finite_value (digit_value i) n).2.2 hw))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) (sub_pos.mpr hd))) he

end Erdos837.Twin
