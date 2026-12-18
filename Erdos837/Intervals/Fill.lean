import Erdos837.Intervals.Overlap

/-!
# Filling a closed interval with one-sided limits of finite values

We use successive finite meshes instead of constructing a limiting tree.
Each stage keeps a reachable point below the target, close enough for the
next stage to reach it. Vanishing mesh size puts the target in the spectrum.
-/

namespace Erdos837.Intervals
open Filter Topology

variable {j N : ℕ} {t : ℝ}

private theorem refine_mesh
    (ho : ∀ m ≥ N, gap j m m ≤ span j (m+1) (m+1))
    (ht : t ∈ Set.Icc (v (j+1)) (v (j+1) + span j N N)) (m : ℕ) (hm : N ≤ m) :
    ∃ x, Reach (m+m) j x ∧ x ≤ t ∧ t-x ≤ span j m m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨_,Reach.bottom _ _,ht.1,by linarith only [ht.2]⟩
  | succ m hm ih =>
    obtain ⟨x,hx,hxt,hi⟩ := ih
    obtain ⟨u,hu,mesh⟩ := vary j m m hx
    obtain ⟨y,hy,hyt,hg⟩ := mesh.cover hxt (by linarith only [hi,hu])
    rw [show (m+1)+(m+1) = m+m+1+1 by omega]
    exact ⟨y,hy.next,hyt,hg.trans (ho m hm)⟩

theorem fill (ho : ∀ m ≥ N, gap j m m ≤ span j (m+1) (m+1))
    (ht : t ∈ Set.Icc (v (j+1)) (v (j+1) + span j N N)) : Below t := by
  apply Below.limit
  intro ε hε
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop N).and
    ((vanishing j).eventually (gt_mem_nhds hε))).exists
  obtain ⟨x,hx,hxt,hi⟩ := refine_mesh ho ht m hm
  obtain ⟨u,hu,mesh⟩ := vary j m m hx
  obtain ⟨y,hy,hyt,hg⟩ := mesh.cover hxt (by linarith only [hi,hu])
  exact ⟨y,hy.valid.2,hyt,hg.trans_lt he⟩

theorem band (j : ℕ) :
    ∃ r, v (j+1) < r ∧ r ≤ v j ∧ ∀ t ∈ Set.Icc (v (j+1)) r, Below t := by
  obtain ⟨N,ho⟩ := eventually_atTop.mp (overlap j)
  obtain ⟨y,hy,mesh⟩ := vary j N N (Reach.bottom _ _)
  have he := mesh.right.valid.1.2
  exact ⟨_,lt_add_of_pos_right _ (span_pos j N N),by linarith only [hy,he],
    fun _ ht => fill ho ht⟩

/-- Stay strictly below the right endpoint of the filled interval. -/
theorem inside (j : ℕ) :
    ∃ r, v (j+1) < r ∧ r < v j ∧ ∀ t ∈ Set.Icc (v (j+1)) r, RightLimit t := by
  obtain ⟨r,hl,hr,hf⟩ := band j
  obtain ⟨s,hls,hsr⟩ := exists_between hl
  refine ⟨s,hls,hsr.trans_le hr,?_⟩
  intro t ht b htb
  obtain ⟨u,htu,hu⟩ := exists_between (lt_min htb (ht.2.trans_lt hsr))
  obtain ⟨z,hz,htz,hzu⟩ := (hf u ⟨ht.1.trans htu.le,(lt_min_iff.mp hu).2.le⟩).between htu
  exact ⟨z,hz,htz,hzu.trans_lt (lt_min_iff.mp hu).1⟩

end Erdos837.Intervals
