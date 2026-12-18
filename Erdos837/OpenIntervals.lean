import Erdos837.Intervals.Fill

/-!
# Disjoint open intervals accumulating from above

The actual intervals lie in the narrower closed window
`[0.2431044816, 0.2431044840]`. The limit itself is a non-jump.
-/

noncomputable section
namespace Erdos837
open Filter Topology Hypergraph
open Intervals (v v_box v_below v_strict P₀ P₁ inside)

/-- Normalized accumulation point of the balanced-path intervals. -/
def intervalLimit := 6 * sInf (Set.range v)

private theorem lower_bound : IsGLB (Set.range v) (sInf (Set.range v)) := by
  refine isGLB_csInf (Set.range_nonempty _) ?_
  exact ⟨P₀,by rintro _ ⟨n,rfl⟩; exact (v_box n).1⟩

private theorem above (n : ℕ) : sInf (Set.range v) < v n :=
  (lower_bound.1 (Set.mem_range_self (n+1))).trans_lt (v_strict n.lt_succ_self)

theorem intervalLimit_bounds :
    0.2431044816 ≤ intervalLimit ∧ intervalLimit < 0.2431044840 := by
  have hl : P₀ ≤ sInf (Set.range v) :=
    lower_bound.2 (by rintro _ ⟨n,rfl⟩; exact (v_box n).1)
  have hu := (above 0).trans_le (v_box 0).2
  unfold P₀ at hl
  unfold P₁ at hu
  unfold intervalLimit
  constructor <;> linarith

theorem intervalLimit_nonjump :
    ∀ β > intervalLimit, ¬ Hypergraph.HasDensityJump 3 intervalLimit β true := by
  apply RightLimit.nonjump
  intro b hb
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hb
  obtain ⟨z,hz,h₁,h₂⟩ := (v_below n).between (above n)
  exact ⟨z,hz,h₁,h₂.trans_lt hn⟩

/-- Pairwise disjoint nondegenerate open intervals of non-jumps. Both
endpoints converge to a non-jump strictly below every interval. -/
theorem open_intervals :
    ∃ (p : ℝ) (l r : ℕ → ℝ),
      0.24310448 < p ∧ p < 0.24310449 ∧
      (∀ β > p, ¬ Hypergraph.HasDensityJump 3 p β true) ∧
      Tendsto l atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 p) ∧
      Pairwise (fun i j => Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j))) ∧
      ∀ n, p < l n ∧ l n < r n ∧ r n < 0.24310449 ∧
        ∀ α ∈ Set.Ioo (l n) (r n), ∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true := by
  choose r hr using inside
  have hv := tendsto_atTop_isGLB v_strict.antitone lower_bound
  have hl : Tendsto (fun n ↦ v (n+1)) atTop (𝓝 (sInf (Set.range v))) :=
    hv.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto r atTop (𝓝 (sInf (Set.range v))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hv
      (fun n => (hr n).1.le) (fun n => (hr n).2.1.le)
  obtain ⟨hp₁,hp₂⟩ := intervalLimit_bounds
  refine ⟨intervalLimit, fun n ↦ 6 * v (n+1), fun n ↦ 6 * r n, by linarith, by linarith,
    intervalLimit_nonjump, hl.const_mul 6, hu.const_mul 6, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' := (hr j).2.1.trans_le (v_strict.antitone (show i+1 ≤ j from h))
      linarith only [h',hxi.1,hxj.2]
    · have h' := (hr i).2.1.trans_le (v_strict.antitone (show j+1 ≤ i from h))
      linarith only [h',hxi.2,hxj.1]
  · intro n
    obtain ⟨hlr,hrv,hs⟩ := hr n
    have hn := (v_box n).2
    unfold P₁ at hn
    refine ⟨mul_lt_mul_of_pos_left (above (n+1)) (by norm_num),by linarith,
      by linarith,?_⟩
    intro α hα
    have ht := hs (α/6) ⟨by linarith only [hα.1],by linarith only [hα.2]⟩
    simpa only [show 6*(α/6) = α by ring] using ht.nonjump

end Erdos837
