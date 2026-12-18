import Erdos837.Intervals.Pure

/-!
# The ladder of one-sided limits

For the uniform choice of the higher digit at every depth, take a supremum
over finite truncations with terminal value `P₀`. A second truncation, using
the full operation and terminal value zero, approximates the resulting
limit from below by values of actual finite graphs.
-/

noncomputable section
namespace Erdos837.Intervals
open Filter Topology
open Twin (digit digit_box digit_value digit_strict)

/-- Approximation from below is stronger than membership in the closed spectrum. -/
def Below (y : ℝ) : Prop := ∀ ε > 0, ∃ z, IsValue z ∧ z ≤ y ∧ y - z < ε

theorem Below.between {x y : ℝ} (hy : Below y) (hx : x < y) :
    ∃ z, IsValue z ∧ x < z ∧ z ≤ y := by
  obtain ⟨z,hz,hzy,h⟩ := hy (y-x) (sub_pos.mpr hx)
  exact ⟨z,hz,by linarith,hzy⟩

theorem Below.limit {x : ℝ} (h : ∀ ε > 0, ∃ y, Below y ∧ y ≤ x ∧ x-y < ε) :
    Below x := by
  intro ε he
  obtain ⟨y,hy,hyx,hxy⟩ := h (ε/2) (by linarith)
  obtain ⟨z,hz,hzy,hyz⟩ := hy (ε/2) (by linarith)
  exact ⟨z,hz,hzy.trans hyx,by linarith⟩

theorem Below.op {d p q : ℝ} (hd : IsValue d) (hp : Below p) (hq : Below q)
    (he : Φ d p q = Ψ d p q) : Below (Ψ d p q) := by
  intro ε hε
  obtain ⟨x,hx,hxp,hex⟩ := hp ε hε
  obtain ⟨y,hy,hyq,hey⟩ := hq ε hε
  refine ⟨_,finite_op hd hx hy,(full_mono le_rfl hxp hyq).trans_eq he,?_⟩
  linarith only [upper (le_refl d) hxp hyq, restricted_le d x y, hex,hey,hε]

private def trunc : ℕ → ℕ → ℝ
  | 0, _ => P₀
  | k+1, j => Ψ (digit j) (trunc k (j+1)) (trunc k (j+1))

private theorem trunc_box (k j : ℕ) : trunc k j ∈ Box := by
  induction k generalizing j with
  | zero => exact ⟨le_rfl,by norm_num [trunc,P₀,P₁]⟩
  | succ k ih =>
    have h := box_bounds (digit_box j) (ih (j+1)) (ih (j+1))
    exact ⟨h.1.le,h.2⟩

private theorem trunc_anti (k : ℕ) : Antitone (trunc k) := by
  induction k with
  | zero => exact fun _ _ _ => le_rfl
  | succ k ih =>
    intro i j hij
    have ha := ih (Nat.succ_le_succ hij)
    exact mono (digit_strict.antitone hij) ha ha

def v (j : ℕ) := sSup (Set.range fun k ↦ trunc k j)

private theorem trunc_le (k j : ℕ) : trunc k j ≤ v j := by
  apply le_csSup _ (Set.mem_range_self k)
  exact ⟨P₁,by rintro _ ⟨i,rfl⟩; exact (trunc_box i j).2⟩

theorem v_box (j : ℕ) : v j ∈ Box := by
  refine ⟨trunc_le 0 j,csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (trunc_box i j).2

private theorem anti : Antitone v := by
  intro i j hij
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k,rfl⟩
  exact (trunc_anti k hij).trans (trunc_le k i)

theorem recurrence (j : ℕ) : v j = Ψ (digit j) (v (j+1)) (v (j+1)) := by
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k,rfl⟩
    cases k with
    | zero => exact (box_bounds (digit_box j) (v_box _) (v_box _)).1.le
    | succ k => exact mono le_rfl (trunc_le k _) (trunc_le k _)
  · by_contra! h
    let δ := Ψ (digit j) (v (j+1)) (v (j+1)) - v j
    have hδ : 0 < δ := sub_pos.mpr h
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (show v (j+1) - δ < v (j+1) by linarith)
    have ht := trunc_le (k+1) j
    rw [trunc] at ht
    have hu := upper (le_refl (digit j)) (trunc_le k (j+1)) (trunc_le k (j+1))
    unfold δ at hk
    linarith only [hu,h,hk,ht]

theorem v_strict : StrictAnti v := by
  intro i j h
  have hd := digit_strict h
  have ha : v (j+1) ≤ v (i+1) := anti (Nat.succ_le_succ h.le)
  linarith only [lower hd.le ha ha,hd,ha,recurrence i,recurrence j]

private theorem approx (k j : ℕ) :
    ∃ y, IsValue y ∧ y ≤ v j ∧ v j - y ≤ 0.001^k := by
  induction k generalizing j with
  | zero =>
    obtain ⟨hl,hu⟩ := v_box j
    unfold P₀ at hl
    unfold P₁ at hu
    exact ⟨0,zero_value,by linarith,by norm_num; linarith⟩
  | succ k ih =>
    obtain ⟨y,hy,hyv,he⟩ := ih (j+1)
    have h := (anti j.le_succ).trans_eq (recurrence j)
    have ha := agree (digit_box j) (v_box (j+1)) (v_box (j+1)) h h
    refine ⟨_,finite_op (digit_value j) hy hy,?_,?_⟩
    · exact (full_mono le_rfl hyv hyv).trans_eq (ha.trans (recurrence j).symm)
    · rw [pow_succ]
      linarith only [recurrence j, upper (le_refl (digit j)) hyv hyv,
        restricted_le (digit j) y y,he,show (0:ℝ) ≤ 0.001^k by positivity]

theorem v_below (j : ℕ) : Below (v j) := by
  intro ε hε
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (0.001 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,hv,he⟩ := approx k j
  exact ⟨y,hy,hv,he.trans_lt hk⟩

end Erdos837.Intervals
