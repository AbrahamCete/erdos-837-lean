import Erdos837.Graph
import Mathlib.Analysis.Real.Sqrt

/-!
# Pair extension at the boundary

The extension uses two equally large independent classes in place of
the two added vertices. We keep the original graph without blowing it up.
In this way even the reverse extraction of a growing set is quantitative.
-/

noncomputable section
namespace Erdos837
open Finset Filter Topology Hypergraph

def alphaStar : ℝ := (189 + 15 * Real.sqrt 5) / 961

namespace Pair

def blend (z s : ℝ) : ℝ := 3/2 * s * (1-s)^2 + z*s^3

def opt : ℝ := (18 - 3 * Real.sqrt 5) / 31

theorem opt_pos : 0 < opt := by
  unfold opt
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem blend_gap (s : ℝ) : alphaStar - blend (2/9) s =
    (s - opt)^2 * (1 + Real.sqrt 5/3 - 31/18*s) := by
  unfold alphaStar blend opt
  linear_combination ((27 - 3 * Real.sqrt 5)/961 - 3/62*s) *
    Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

theorem blend_opt : blend (2/9) opt = alphaStar := by
  exact (sub_eq_zero.mp (by simpa using blend_gap opt : alphaStar - blend (2/9) opt = 0)).symm

theorem blend_le {s : ℝ} (hs : s ≤ 1) : blend (2/9) s ≤ alphaStar := by
  rw [← sub_nonneg, blend_gap]
  have h : 13/6 ≤ Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem blend_gt {d : ℝ} (h : 2/9 < d) : alphaStar < blend d opt := by
  rw [← blend_opt, blend, blend]
  exact add_lt_add_right (mul_lt_mul_of_pos_right h (pow_pos opt_pos _)) _

/-- Two new classes, each of order asymptotic to `ratio` times the old order. -/
def ratio : ℝ := (3 + Real.sqrt 5) / 6

def extra (n : ℕ) := ⌊ratio * (n : ℝ)⌋₊

def extended (n : ℕ) := extra n + (n + extra n)

theorem extended_tendsto : Tendsto extended atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ extended n by unfold extended; omega) tendsto_id

theorem share_tendsto :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / extended n) atTop (𝓝 opt) := by
  have hr : 0 < ratio := by unfold ratio; positivity
  have he : Tendsto (fun n : ℕ ↦ (extra n : ℝ) / n) atTop (𝓝 ratio) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop
  have hf : 1 / (ratio + (1 + ratio)) = opt := by
    rw [div_eq_iff (by positivity : ratio + (1 + ratio) ≠ 0)]
    unfold opt ratio
    linear_combination (1/31) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  rw [← hf]
  have h := (tendsto_const_nhds (x := (1:ℝ))).div
    (he.add ((tendsto_const_nhds (x := (1:ℝ))).add he)) (by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change (1:ℝ) / ((extra n:ℝ)/n + (1 + (extra n:ℝ)/n)) = (n:ℝ)/extended n
  unfold extended
  push_cast
  field_simp

variable {n : ℕ} {H : Finset (Finset (Fin n))} {K : Finset (Finset (Fin (extended n)))}

/-- Exact edge counts, including the projection of every induced subgraph. -/
structure Extension (H : Finset (Finset (Fin n)))
    (K : Finset (Finset (Fin (extended n)))) : Prop where
  uniform : K.IsUniform 3
  total : (K.card : ℝ) = H.card + (extra n : ℝ) * n * extra n
  restrict : ∀ S : Finset (Fin (extended n)),
    ∃ (U : Finset (Fin n)) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      (S.card : ℝ) = a + ((U.card : ℝ) + b) ∧
      ((K.hypergraphInduce S).card : ℝ) =
        (H.hypergraphInduce U).card + a * U.card * b

theorem extension (hu : H.IsUniform 3) : ∃ K, Extension H K := by
  let V := Fin (extra n) ⊕ Fin n ⊕ Fin (extra n)
  let e : V ≃ Fin (extended n) := Fintype.equivFinOfCardEq (by simp [V,extended])
  have hg : IsGraph (score H) := ⟨H, hu, fun _ => rfl⟩
  obtain ⟨K,hk,he⟩ := (hg.transversal (V := Fin (extra n))
    (graph_empty (V := Fin (extra n)))).rename e.injective
  refine ⟨K,hk,?_,fun S => ?_⟩
  · simpa [score] using he (fun _ ↦ 1)
  · let w : Fin (extended n) → ℝ := fun i ↦ if i ∈ S then 1 else 0
    let U := univ.filter (fun i : Fin n ↦ e (.inr (.inl i)) ∈ S)
    let a := ∑ i, w (e (.inl i))
    let b := ∑ i, w (e (.inr (.inr i)))
    have hn (i) : 0 ≤ w i := by unfold w; split <;> norm_num
    have hu : ∀ i, w (e (.inr (.inl i))) = if i ∈ U then 1 else 0 := by
      intro i; simp [w,U]
    have hsum {k : ℕ} (T : Finset (Fin k)) :
        ∑ i, (if i ∈ T then (1:ℝ) else 0) = T.card := by
      rw [← sum_filter]
      simp
    refine ⟨U, a, b, sum_nonneg (fun _ _ => hn _), sum_nonneg (fun _ _ => hn _), ?_, ?_⟩
    · have htot : (S.card : ℝ) = ∑ i : V, w (e i) :=
        (hsum S).symm.trans (e.sum_comp w).symm
      rw [htot, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [hu, hsum]
      rfl
    · have h := he w
      dsimp only at h
      simp_rw [hu, score_indicator, hsum, add_zero] at h
      exact (score_indicator K S).symm.trans h

theorem density_le_one {k m : ℕ} (hm : m ≤ k.choose 3) : (m:ℝ) / k.choose 3 ≤ 1 := by
  by_cases h : k.choose 3 = 0
  · simp [h]
  · have h' : (0 : ℝ) < k.choose 3 := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_iff₀ h',one_mul]
    exact_mod_cast hm

theorem graph_density_le (hu : H.IsUniform 3) : edgeDensity 3 H ≤ 1 := by
  apply density_le_one
  simpa [hypergraphInduce] using induced_le hu univ

theorem corr_le_one {k : ℕ} (hk : 3 ≤ k) : corr k ≤ 1 := by
  have ht : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  rw [corr_eq hk]
  have h : 0 ≤ 1 - 2 / (k:ℝ) := sub_nonneg.mpr (by rw [div_le_iff₀ hp]; linarith)
  exact (mul_le_of_le_one_left h (sub_le_self _ (by positivity))).trans
    (sub_le_self _ (by positivity))

theorem card_density {k m : ℕ} (hm : m ≤ k.choose 3) :
    6 * (m:ℝ) ≤ (m / (k.choose 3 : ℝ)) * (k:ℝ)^3 := by
  rcases lt_or_ge k 3 with h|h
  · rw [Nat.choose_eq_zero_of_lt h] at hm
    simp [Nat.eq_zero_of_le_zero hm]
  · have hp : 0 < k := by omega
    rw [← div_le_iff₀ (by positivity : 0 < (k:ℝ)^3), ← corr_density h]
    exact mul_le_of_le_one_left (by positivity) (corr_le_one h)

theorem Extension.total_density (h : Extension H K) (hn : 3 ≤ n) :
    corr (extended n) * edgeDensity 3 K =
      blend (corr n * edgeDensity 3 H) ((n:ℝ) / extended n) := by
  have he : 3 ≤ extended n := by unfold extended; omega
  have hp : 0 < n := by omega
  rw [edgeDensity, corr_density he, edgeDensity, corr_density hn, h.total]
  unfold blend extended
  push_cast
  field_simp
  ring

/-- A large score on the extension must come from the old class.
The formula remains valid even when it contains fewer than three vertices. -/
theorem Extension.restrict_bound (h : Extension H K) (hu : H.IsUniform 3)
    (S : Finset (Fin (extended n))) :
    ∃ U : Finset (Fin n), U.card ≤ S.card ∧
      (3 ≤ S.card → corr S.card * (((K.hypergraphInduce S).card : ℝ) / S.card.choose 3) ≤
        blend (((H.hypergraphInduce U).card : ℝ) / U.card.choose 3) ((U.card : ℝ) / S.card)) := by
  obtain ⟨U,a,b,ha,hb,hs,hk⟩ := h.restrict S
  refine ⟨U, ?_, fun h₃ => ?_⟩
  · have hl : (U.card : ℝ) ≤ S.card := by linarith
    exact_mod_cast hl
  have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have he := card_density (induced_le hu U)
  rw [corr_density h₃, hk, blend]
  let d := ((H.hypergraphInduce U).card : ℝ) / U.card.choose 3
  have hu' := mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) (sq_nonneg (a-b))
  calc
    _ ≤ (d * (U.card : ℝ)^3 + 3/2 * U.card * ((S.card:ℝ) - U.card)^2) / (S.card:ℝ)^3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hs]
      unfold d
      linarith only [he, hu']
    _ = _ := by
      change _ = _ + d * _
      field_simp
      ring

theorem extract {s z δ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : z ≤ 1) (hd : 0 < δ)
    (h : alphaStar + δ < blend z s) :
    2/9 + δ < z ∧ δ < s := by
  have hs₃ : s^3 ≤ s := pow_le_of_le_one hs hs' (by decide)
  have ht : δ < (z-2/9)*s^3 := by
    have := blend_le hs'
    unfold blend at *
    linarith
  constructor
  · by_contra! hle
    have hw := mul_le_mul_of_nonneg_right (show z - 2/9 ≤ δ by linarith) (pow_nonneg hs 3)
    linarith [mul_le_of_le_one_right hd.le (hs₃.trans hs')]
  · exact ht.trans_le ((mul_le_of_le_one_left (pow_nonneg hs _) (by linarith)).trans hs₃)

end Pair

end Erdos837
