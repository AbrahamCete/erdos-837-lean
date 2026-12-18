import Erdos837.Substitution

/-! # The unnormalized value of the tight five-cycle

A cyclic sum of squares gives the exact maximum at equal weights.
-/

noncomputable section
namespace Erdos837.Twin

def cycle (x : Fin 5 → ℝ) :=
  x 0*x 1*x 2 + x 1*x 2*x 3 + x 2*x 3*x 4 + x 3*x 4*x 0 + x 4*x 0*x 1

theorem cycle_graph : IsGraph cycle := by
  apply (graph_triples (V := Fin 5)
    [{0,1,2},{1,2,3},{2,3,4},{3,4,0},{4,0,1}] (by decide +kernel)).congr
  intro x
  simp [cycle]
  ring

private def slack (a b c d e : ℝ) : ℝ :=
  (b+e-c-d)^2 + 2*(b+e-2*a)^2 + 2*(c+d-2*a)^2 +
    50*(b-e-(c-d))^2 + 3*(b-e)^2 + 3*(c-d)^2

private theorem slack_nonneg (a b c d e : ℝ) : 0 ≤ slack a b c d e := by
  unfold slack
  positivity

theorem cycle_bound (x : Fin 5 → ℝ) (hx : x ∈ weights _) : cycle x ≤ 1/25 := by
  have h (a b c d e : ℝ) (ha : 0 ≤ a) : 0 ≤ a * slack a b c d e :=
    mul_nonneg ha (slack_nonneg _ _ _ _ _)
  have he : 16 * ((∑ i, x i)^3 - 25 * cycle x) =
      x 0 * slack (x 0) (x 1) (x 2) (x 3) (x 4) +
      x 1 * slack (x 1) (x 2) (x 3) (x 4) (x 0) +
      x 2 * slack (x 2) (x 3) (x 4) (x 0) (x 1) +
      x 3 * slack (x 3) (x 4) (x 0) (x 1) (x 2) +
      x 4 * slack (x 4) (x 0) (x 1) (x 2) (x 3) := by
    rw [Fin.sum_univ_five]
    unfold slack cycle
    ring
  rw [hx.2] at he
  linarith only [he,h _ (x 1) (x 2) (x 3) (x 4) (hx.1 0),
    h _ (x 2) (x 3) (x 4) (x 0) (hx.1 1),h _ (x 3) (x 4) (x 0) (x 1) (hx.1 2),
    h _ (x 4) (x 0) (x 1) (x 2) (hx.1 3),h _ (x 0) (x 1) (x 2) (x 3) (hx.1 4)]

def cyclePiece : Piece where
  V := Fin 5
  finite := inferInstance
  inhabited := inferInstance
  P := cycle
  graph := cycle_graph
  value := 1/25
  upper := cycle_bound
  lower := ⟨fun _ ↦ 1/5, ⟨fun _ => by norm_num,by norm_num⟩,by norm_num [cycle]⟩

end Erdos837.Twin
