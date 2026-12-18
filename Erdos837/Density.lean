import Erdos837.Blowup

/-! # Density and sampling

At order `n` the factor `corr n` converts edge density to six times the
polynomial at uniform weights. Sampling an induced subgraph of fixed
order preserves expected density, without any asymptotic error.
-/

noncomputable section
namespace Erdos837
open Finset Filter Topology Hypergraph

def corr (n : ℕ) : ℝ := 6 * (n.choose 3 : ℝ) / (n : ℝ)^3

theorem corr_eq {n : ℕ} (hn : 3 ≤ n) :
    corr n = (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.descFactorial_succ, Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.factorial] at he
  unfold corr
  rw [← he]
  field_simp

theorem corr_tendsto : Tendsto corr atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have q := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h).mul
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h.const_mul 2))
  norm_num at q
  exact q.congr' <| (eventually_ge_atTop 3).mono fun n hn => by
    simpa [Function.comp_def, div_eq_mul_inv] using (corr_eq hn).symm

theorem corr_pos {n : ℕ} (hn : 3 ≤ n) : 0 < corr n := by
  have h : 0 < n.choose 3 := Nat.choose_pos hn
  have h' : 0 < n := by omega
  unfold corr
  positivity

theorem corr_density {n : ℕ} (hn : 3 ≤ n) (m : ℝ) :
    corr n * (m / (n.choose 3 : ℝ)) = 6 * m / (n : ℝ)^3 := by
  have h : 0 < n.choose 3 := Nat.choose_pos hn
  have h' : 0 < n := by omega
  unfold corr
  field_simp

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {S : Finset V}

theorem induce_uniform {r : ℕ} (hu : H.IsUniform r) (S : Finset V) :
    (H.hypergraphInduce S).IsUniform r :=
  fun e he => hu e (mem_filter.mp he).1

theorem induced_le (hu : H.IsUniform 3) (S : Finset V) :
    (H.hypergraphInduce S).card ≤ S.card.choose 3 := by
  rw [← card_powersetCard]
  exact card_le_card fun e he => mem_powersetCard.mpr
    ⟨(mem_filter.mp he).2, hu e (mem_filter.mp he).1⟩

theorem induced_trans {T : Finset V} (h : T ⊆ S) :
    (H.hypergraphInduce S).hypergraphInduce T = H.hypergraphInduce T := by
  ext e
  simp only [hypergraphInduce, mem_filter]
  exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, a.2.trans h⟩, a.2⟩⟩

theorem induced_sum (hu : H.IsUniform 3) (S : Finset V) {m : ℕ} (hm : 3 ≤ m) :
    ∑ T ∈ S.powersetCard m, (H.hypergraphInduce T).card =
      (H.hypergraphInduce S).card * (S.card - 3).choose (m - 3) := by
  let G := H.hypergraphInduce S
  calc
    _ = ∑ T ∈ S.powersetCard m, ∑ e ∈ G, if e ⊆ T then 1 else 0 := by
      refine sum_congr rfl fun T hT => ?_
      rw [← card_filter, ← induced_trans (H := H) (mem_powersetCard.mp hT).1]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_const_nat ?_
      intro e he
      rw [← card_filter, card_filter_powersetCard_subset e S m (mem_filter.mp he).2
        (by rw [induce_uniform hu S e he]; exact hm), induce_uniform hu S e he]

/-- Every common upper bound on the densities of the `m`-sets bounds the
density on the ambient vertex set. -/
theorem density_le_by_sampling (hu : H.IsUniform 3) {m : ℕ} (hm : 3 ≤ m) (hs : m ≤ S.card)
    (b : ℝ) (h : ∀ T ⊆ S, T.card = m →
      ((H.hypergraphInduce T).card : ℝ) / (m.choose 3 : ℝ) ≤ b) :
    ((H.hypergraphInduce S).card : ℝ) / (S.card.choose 3 : ℝ) ≤ b := by
  have hp : (0 : ℝ) < m.choose 3 := by exact_mod_cast Nat.choose_pos hm
  have hq : (0 : ℝ) < S.card.choose 3 := by exact_mod_cast Nat.choose_pos (hm.trans hs)
  have hr : (0 : ℝ) < (S.card - 3).choose (m - 3) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hs 3)
  have hsum : ∑ T ∈ S.powersetCard m, ((H.hypergraphInduce T).card : ℝ) ≤
      ∑ _T ∈ S.powersetCard m, b * (m.choose 3 : ℝ) := by
    refine sum_le_sum fun T hT => ?_
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hT
    exact (div_le_iff₀ hp).mp (h T h₁ h₂)
  rw [← Nat.cast_sum, induced_sum hu S hm, sum_const, nsmul_eq_mul,
    card_powersetCard, mul_left_comm, ← Nat.cast_mul, Nat.choose_mul hm, Nat.cast_mul, Nat.cast_mul,
    ← mul_assoc] at hsum
  exact (div_le_iff₀ hq).mpr (le_of_mul_le_mul_right hsum hr)

omit [DecidableEq V] in
theorem rounded [Fintype V] {w : V → ℝ} (hw : w ∈ weights V) :
    ∃ (r : ℕ → V → ℕ), Tendsto (fun n ↦ ∑ i, r n i) atTop atTop ∧
      Tendsto (fun n i ↦ (∑ j, (r n j : ℝ))⁻¹ * r n i) atTop (𝓝 w) := by
  let r (n : ℕ) (i : V) := ⌊w i * (n : ℝ)⌋₊
  let v (n : ℕ) : ℝ := ∑ i, (r n i : ℝ)
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h (i : V) : Tendsto (fun n ↦ (r n i : ℝ) / n) atTop (𝓝 (w i)) :=
    (tendsto_nat_floor_mul_div_atTop (hw.1 i)).comp hc
  have hv : Tendsto (fun n ↦ v n / n) atTop (𝓝 1) := by
    simpa [v, div_eq_mul_inv, sum_mul, hw.2] using tendsto_finsetSum univ (fun i _ => h i)
  refine ⟨r, ?_, tendsto_pi_nhds.mpr fun i => ?_⟩
  · rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hv.pos_mul_atTop one_pos hc).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [v, div_mul_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]
  · have hh := (h i).div hv one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply, div_div_div_cancel_right₀ (show (n : ℝ) ≠ 0 by positivity), div_eq_inv_mul]

/-- Rounded blow-ups of any fixed weighting approach its normalized score. -/
theorem blowup_sequence [Fintype V] (hu : H.IsUniform 3) {w : V → ℝ}
    (hw : w ∈ weights V) :
    ∃ (v : ℕ → ℕ) (f : ∀ n, Fin (v n) → V), Tendsto v atTop atTop ∧
      Tendsto (fun n ↦ edgeDensity 3 (blow H (fiber (f n)))) atTop (𝓝 (6 * score H w)) := by
  obtain ⟨r, hr, hw'⟩ := rounded hw
  choose f hf using fun n => prescribed_fibers (r n)
  let v (n : ℕ) := ∑ i, r n i
  have hv : Tendsto v atTop atTop := hr
  have h := (((score_continuous H).continuousAt.tendsto.comp hw').const_mul 6).div
    (corr_tendsto.comp hv) one_ne_zero
  rw [div_one] at h
  refine ⟨v, f, hv, h.congr' ?_⟩
  filter_upwards [hv.eventually (eventually_ge_atTop 3)] with n hn
  change 6 * score H (fun i ↦ (∑ j, (r n j : ℝ))⁻¹ * r n i) / corr (v n) = _
  rw [edgeDensity, card_blow H (separated_fiber (f n)), div_eq_iff (corr_pos hn).ne',
    mul_comm _ (corr (v n)), corr_density hn]
  simp_rw [hf, ← Nat.cast_sum]
  rw [score_scale hu _ (fun i ↦ (r n i : ℝ))]
  simp only [v, inv_pow, div_eq_mul_inv]
  ring

/-- Weighting obtained from a vertex subset by aggregating its colors. -/
def masses [Fintype V] {n : ℕ} (f : Fin n → V) (T : Finset (Fin n)) (i : V) : ℝ :=
  (T.card : ℝ)⁻¹ * ((fiber f i ∩ T).card : ℝ)

theorem masses_weights [Fintype V] {n : ℕ} (f : Fin n → V) {T : Finset (Fin n)}
    (ht : 0 < T.card) : masses f T ∈ weights V := by
  refine ⟨fun i => by unfold masses; positivity, ?_⟩
  unfold masses
  rw [← mul_sum, sum_fiber_card, inv_mul_cancel₀ (by positivity)]

theorem density_masses [Fintype V] (hu : H.IsUniform 3) {n : ℕ} (f : Fin n → V)
    {T : Finset (Fin n)} (ht : 3 ≤ T.card) :
    corr T.card * (((blow H (fiber f)).hypergraphInduce T).card / (T.card.choose 3 : ℝ)) =
    6 * score H (masses f T) := by
  rw [corr_density ht, card_induced_blow H (separated_fiber f)]
  unfold masses
  rw [score_scale hu _ (fun i ↦ ((fiber f i ∩ T).card : ℝ))]
  simp only [div_eq_mul_inv, inv_pow]
  ring

end Erdos837
