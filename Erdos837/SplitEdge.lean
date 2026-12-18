import Erdos837.Split.Images
import Erdos837.FranklRodl

/-!
# The split-edge non-jump

We start the sequence after 23 steps to use a uniform rational enclosure.
The strict comparison works at every subsequent depth.
-/

noncomputable section
namespace Erdos837
open Hypergraph

namespace Split
open Certificate

def value (n : ℕ) := sSup {y | Top (chain seed (n + 23)) y}

theorem finite_value (n : ℕ) :
    IsValue (value n) ∧ IsGreatest {y | Top (chain seed (n + 23)) y} (value n) := by
  obtain ⟨T, f, u, P, hp, him⟩ := (chain_graph (n + 23)).top
  exact graph_max hp him

theorem strict_drop (n : ℕ) : value (n+1) < value n := by
  obtain ⟨z,hz,hlt⟩ := top_descent seed_terminal (n+22) (finite_value (n+1)).2.1
  exact hlt.trans_le ((finite_value n).2.2 hz)

theorem limit_bounds : lower ≤ sInf (Set.range value) ∧ sInf (Set.range value) ≤ upper ∧
    RightLimit (sInf (Set.range value)) := by
  refine decreasing_values (fun n => (finite_value n).1) (fun n => ?_)
    (fun n => top_upper seed_terminal n (finite_value n).2.1) strict_drop
  obtain ⟨y,hy,hl⟩ := top_lower seed_terminal n
  exact hl.trans ((finite_value n).2.2 hy)

end Split

/-- The normalized limit of the finite split-edge selectors. -/
def splitLimit : ℝ := 6 * sInf (Set.range Split.value)

theorem splitLimit_bounds :
    0.240417679165349521859439236 ≤ splitLimit ∧
    splitLimit ≤ 0.240417679165349521859439238 := by
  obtain ⟨hl,hu,_⟩ := Split.limit_bounds
  unfold Split.Certificate.lower at hl
  unfold Split.Certificate.upper at hu
  unfold splitLimit
  constructor <;> linarith

/-- Finite witnesses for the local criterion, with all subgraphs tested. -/
theorem split_local_witnesses :
    ∃ (n : ℕ → ℕ) (G : (m : ℕ) → Finset (Finset (Fin (n m)))),
      ∀ m, (G m).IsUniform 3 ∧ splitLimit < lagrangian (G m) ∧
        LocalBound (G m) m splitLimit :=
  Split.limit_bounds.2.2.local_witnesses

theorem splitLimit_nonjump : ∀ β > splitLimit, ¬ HasDensityJump 3 splitLimit β true := by
  obtain ⟨n,G,h⟩ := split_local_witnesses
  exact frankl_rodl_nonjump n G (fun m _ => h m)

/-- The split-edge non-jump, with the strict decimal enclosure of the paper. -/
theorem split_edge_nonjump :
    ∃ α : ℝ, (0.24041767916534952185943923 : ℝ) < α ∧
      α < (0.24041767916534952185943924 : ℝ) ∧
      ∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true :=
  ⟨splitLimit, lt_of_lt_of_le (by norm_num) splitLimit_bounds.1,
    lt_of_le_of_lt splitLimit_bounds.2 (by norm_num), splitLimit_nonjump⟩

theorem below_two_sevenths :
    ∃ α : ℝ, α < 2 / 7 ∧ ∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true :=
  ⟨splitLimit, lt_of_le_of_lt splitLimit_bounds.2 (by norm_num), splitLimit_nonjump⟩

end Erdos837
