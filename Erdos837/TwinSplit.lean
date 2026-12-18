import Erdos837.Twin.Digits

/-! # The twin-split limit and the infinite capped family -/

noncomputable section
namespace Erdos837
open Hypergraph

def twinLimit := 6 * Twin.limit 0

theorem twinLimit_bounds :
    0.24258044662013306103908441028 ≤ twinLimit ∧
    twinLimit ≤ 0.24258044662013306103908441031 := by
  obtain ⟨hl,hu,_⟩ := Twin.plain_limit
  unfold Twin.lower at hl
  unfold Twin.upper at hu
  unfold twinLimit
  constructor <;> linarith

theorem twinLimit_nonjump : ∀ β > twinLimit, ¬ HasDensityJump 3 twinLimit β true :=
  Twin.plain_limit.2.2.nonjump

theorem twin_split_nonjump :
    ∃ α : ℝ, (0.24258044662013306103908441 : ℝ) < α ∧
      α < (0.24258044662013306103908442 : ℝ) ∧
      ∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true :=
  ⟨twinLimit, lt_of_lt_of_le (by norm_num) twinLimit_bounds.1,
    lt_of_le_of_lt twinLimit_bounds.2 (by norm_num), twinLimit_nonjump⟩

def cappedLimit (k : ℕ) := 6 * Twin.limit (Twin.digit k)

theorem capped_family :
    StrictAnti cappedLimit ∧ ∀ k, 0.24258567 < cappedLimit k ∧ cappedLimit k < 0.24258579 ∧
      ∀ β > cappedLimit k, ¬ Hypergraph.HasDensityJump 3 (cappedLimit k) β true := by
  refine ⟨fun _ _ h => mul_lt_mul_of_pos_left (Twin.capped_strict h) (by norm_num), ?_⟩
  intro k
  have hl := (Twin.capped_limit (k+1)).1.trans_lt (Twin.capped_strict k.lt_succ_self)
  have hu := (Twin.inf_le k 1).trans_lt ((Twin.capped_drop k (by decide : 0 < 1)).trans_le
    (Twin.capped_bounds k 0).2)
  change Twin.F₀ < Twin.limit (Twin.digit k) at hl
  unfold Twin.F₀ at hl
  unfold Twin.F₁ at hu
  exact ⟨by unfold cappedLimit; linarith, by unfold cappedLimit; linarith,
    (Twin.capped_limit k).2.2.nonjump⟩

theorem infinitely_many_nonjumps :
    {α : ℝ | 0.24258567 < α ∧ α < 0.24258579 ∧
      ∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true}.Infinite := by
  apply (Set.infinite_range_of_injective capped_family.1.injective).mono
  rintro _ ⟨n,rfl⟩
  exact capped_family.2 n

end Erdos837
