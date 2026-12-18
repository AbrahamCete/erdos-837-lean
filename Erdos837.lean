import Erdos837.SplitEdge
import Erdos837.Boundary
import Erdos837.TwinSplit
import Erdos837.OpenIntervals

/-! # The non-jump theorem of the preprint, in normalized units -/

namespace Erdos837
open Filter Topology Hypergraph

/-- All four assertions of the first main theorem. The last two limits
express convergence of the intervals, not just of selected points. -/
theorem main_theorem :
    (∃ α : ℝ, 0.24041767916534952185943923 < α ∧ α < 0.24041767916534952185943924 ∧
      ∀ β > α, ¬ HasDensityJump 3 α β true) ∧
    (∃ α : ℝ, 0.24258044662013306103908441 < α ∧ α < 0.24258044662013306103908442 ∧
      ∀ β > α, ¬ HasDensityJump 3 α β true) ∧
    {α : ℝ | 0.24258567 < α ∧ α < 0.24258579 ∧
      ∀ β > α, ¬ HasDensityJump 3 α β true}.Infinite ∧
    ∃ (p : ℝ) (l r : ℕ → ℝ),
      0.24310448 < p ∧ p < 0.24310449 ∧
      (∀ β > p, ¬ HasDensityJump 3 p β true) ∧
      Tendsto l atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 p) ∧
      Pairwise (fun i j => Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j))) ∧
      ∀ n, p < l n ∧ l n < r n ∧ r n < 0.24310449 ∧
        ∀ α ∈ Set.Ioo (l n) (r n), ∀ β > α, ¬ HasDensityJump 3 α β true :=
  ⟨split_edge_nonjump, twin_split_nonjump, infinitely_many_nonjumps, open_intervals⟩

end Erdos837
