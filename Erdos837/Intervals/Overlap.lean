import Erdos837.Intervals.Paths
import Mathlib.Data.Nat.Choose.Central

/-!
# Overlap of consecutive balanced levels

The exact ratio between the two exponential bases is less than three.
A simple lower bound on the central binomial coefficients therefore
suffices; asymptotic estimates are not needed.
-/

noncomputable section
namespace Erdos837.Intervals
open Filter Topology
open Twin (digitConstant digitConstant_pos lowRate highRate)

private def slow : ℝ := (0.034^3*lowRate)*(0.044^3*lowRate)
private def fast : ℝ := (0.036^3*highRate)*(0.047^3*highRate)

private theorem fast_pos : 0 < fast := by unfold fast highRate; positivity
private theorem slow_pos : 0 < slow := by unfold slow lowRate; positivity

theorem rate_comparison : fast < 3*slow := by
  norm_num [fast,slow,lowRate,highRate]

private theorem count (m : ℕ) : 3^m ≤ (m+1).centralBinom := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [pow_succ']
    refine (Nat.mul_le_mul_left 3 ih).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (m+1))
    rw [Nat.succ_mul_centralBinom_succ (m+1), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem balanced (j m : ℕ) : gap j m m = highRate^j * fast^m := by
  rw [gap,fast,mul_assoc,← mul_pow]

private theorem many (j m : ℕ) :
    0.2^3*digitConstant*lowRate^j*slow*(3*slow)^m ≤ span j (m+1) (m+1) := by
  have hc : (3:ℝ)^m ≤ (((m+1)+(m+1)).choose (m+1) : ℝ) := by
    have h := count m
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul] at h
    exact_mod_cast h
  have hp := digitConstant_pos
  have hs := slow_pos
  have hl : 0 < lowRate := by unfold lowRate; positivity
  calc
    _ = 3^m * (0.2^3*digitConstant*lowRate^j*slow^(m+1)) := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hc (by positivity :
        0 ≤ 0.2^3*digitConstant*lowRate^j*slow^(m+1))).trans_eq
      rw [span,slow,mul_pow]
      ring

theorem vanishing (j : ℕ) : Tendsto (fun m ↦ gap j m m) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one fast_pos.le
    (by norm_num [fast,highRate] : fast < 1)
  simpa only [balanced,mul_zero] using ht.const_mul (highRate^j)

/-- The next balanced level can always bridge one step of the preceding
level once the depth is large enough. -/
theorem overlap (j : ℕ) : ∀ᶠ m in atTop, gap j m m ≤ span j (m+1) (m+1) := by
  have hs := slow_pos
  have hf := fast_pos
  have hd := digitConstant_pos
  have hl : 0 < lowRate := by unfold lowRate; positivity
  have hb : 0 < 3*slow := by positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hf.le hb.le)
    ((div_lt_one hb).mpr rate_comparison)
  have hc : 0 < 0.2^3*digitConstant*lowRate^j*slow := by positivity
  have hv := ht.const_mul (highRate^j)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hc)] with m hm
  change highRate^j * (fast/(3*slow))^m < _ at hm
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hb m)] at hm
  rw [balanced]
  exact hm.le.trans (many j m)

end Erdos837.Intervals
