/-
The four interface definitions below are from Google DeepMind's Formal Conjectures,
FormalConjecturesForMathlib/Combinatorics/Hypergraph/{Finite,Extremal}.lean.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace Finset

variable {V : Type*}

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

variable [DecidableEq V]

def hypergraphInduce (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

namespace Hypergraph

open Filter

noncomputable def edgeDensity {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
  (H.card : ℝ) / n.choose r

def HasDensityJump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
  ∀ (v : ℕ → ℕ), Tendsto v atTop atTop →
    ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
      (∀ n, (G n).IsUniform r) →
      (if strict then α < atTop.liminf (fun n ↦ edgeDensity r (G n))
        else α ≤ atTop.liminf (fun n ↦ edgeDensity r (G n))) →
      ∃ S : (n : ℕ) → Finset (Fin (v n)),
        Tendsto (fun n ↦ (S n).card) atTop atTop ∧
        β < atTop.liminf (fun n ↦ ((G n).hypergraphInduce (S n)).card /
          ((S n).card.choose r : ℝ))

end Hypergraph

/-! # Finite three-graphs and their homogeneous scores -/

noncomputable section
namespace Erdos837
open Finset Filter Topology

variable {V : Type*}

/-- Unnormalized edge polynomial. -/
def score (H : Finset (Finset V)) (w : V → ℝ) : ℝ :=
  ∑ e ∈ H, ∏ i ∈ e, w i

theorem score_continuous (H : Finset (Finset V)) : Continuous (score H) := by
  unfold score
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => continuous_apply _

theorem score_scale {H : Finset (Finset V)} (hu : H.IsUniform 3) (a : ℝ) (w : V → ℝ) :
    score H (fun i ↦ a * w i) = a ^ 3 * score H w := by
  unfold score
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_mul_distrib, prod_const, hu e he]

theorem score_nonneg (H : Finset (Finset V)) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ score H w := sum_nonneg fun _ _ => prod_nonneg fun i _ => hw i

/-- Probability vectors in ordinary function coordinates. -/
def weights (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem weight_le_one [Fintype V] {w : V → ℝ} (hw : w ∈ weights V) (i : V) :
    w i ≤ 1 := (single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2

theorem weights_nonempty [Fintype V] (i : V) : (weights V).Nonempty := by
  classical
  refine ⟨fun j ↦ if j = i then 1 else 0, fun j => ?_, by simp⟩
  dsimp; split <;> norm_num

theorem compact_weights (V : Type*) [Fintype V] : IsCompact (weights V) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1))
  · have eq : weights V = (⋂ i, {w : V → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext; simp [weights]
    rw [eq]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  · exact fun _ hw => ⟨hw.1, weight_le_one hw⟩

/-- The normalized Lagrangian. Including zero handles an empty vertex type. -/
def lagrangian [Fintype V] (H : Finset (Finset V)) : ℝ :=
  sSup (insert 0 ((fun w ↦ 6 * score H w) '' weights V))

theorem lagrangian_attained [Fintype V] [Nonempty V] (H : Finset (Finset V)) :
    ∃ w ∈ weights V, lagrangian H = 6 * score H w ∧
      ∀ v ∈ weights V, 6 * score H v ≤ 6 * score H w := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨w, hw, hmax⟩ := (compact_weights V).exists_isMaxOn
    (weights_nonempty i) ((continuous_const.mul (score_continuous H) :
      Continuous (fun w ↦ 6 * score H w)).continuousOn)
  refine ⟨w, hw, ?_, fun _ hv => hmax hv⟩
  apply IsGreatest.csSup_eq
  refine ⟨Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩, ?_⟩
  rintro _ (rfl | ⟨v, hv, rfl⟩)
  · exact mul_nonneg (by norm_num) (score_nonneg H hw.1)
  · exact hmax hv

end Erdos837
