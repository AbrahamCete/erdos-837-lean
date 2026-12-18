import Erdos837.Graph

/-! # Finite values and limits approached from the right -/

noncomputable section
namespace Erdos837
open Hypergraph

/-- Raw Lagrangian of an actual finite nonempty 3-graph. -/
def IsValue (y : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (H : Finset (Finset T)),
    H.IsUniform 3 ∧ lagrangian H = 6 * y

theorem graph_max {T : Type} [Fintype T] [Nonempty T] {P : (T → ℝ) → ℝ}
    (hp : IsGraph P) {S : Set ℝ} (h : ∀ y, y ∈ S ↔ ∃ w ∈ weights T, P w = y) :
    IsValue (sSup S) ∧ IsGreatest S (sSup S) := by
  obtain ⟨H, hu, he⟩ := hp
  obtain ⟨w, hw, hw', hm⟩ := lagrangian_attained H
  have ht : IsGreatest S (score H w) := by
    refine ⟨(h _).mpr ⟨w,hw,(he w).symm⟩, fun y hy => ?_⟩
    obtain ⟨v,hv,rfl⟩ := (h _).mp hy
    linarith [hm v hv, he v]
  rw [ht.csSup_eq]
  exact ⟨⟨T, inferInstance, inferInstance, H, hu, hw'⟩, ht⟩

/-- Arbitrarily close finite values, strictly on the upper side. -/
def RightLimit (a : ℝ) : Prop := ∀ b > a, ∃ y, IsValue y ∧ a < y ∧ y < b

theorem RightLimit.nonjump {a : ℝ} (h : RightLimit a) :
    ∀ β > 6*a, ¬ HasDensityJump 3 (6*a) β true := by
  apply nonjump_of_accumulation
  intro β hab
  obtain ⟨y,⟨T,f,n,H,hu,he⟩,ha,hb⟩ := h (β/6) (by linarith)
  exact ⟨T,f,n,H,hu,by linarith,by linarith⟩

theorem decreasing_values {f : ℕ → ℝ} {a b : ℝ} (hv : ∀ n, IsValue (f n))
    (hl : ∀ n, a ≤ f n) (hu : ∀ n, f n ≤ b) (hd : ∀ n, f (n+1) < f n) :
    a ≤ sInf (Set.range f) ∧ sInf (Set.range f) ≤ b ∧ RightLimit (sInf (Set.range f)) := by
  have h : ∀ x ∈ Set.range f, a ≤ x := by rintro x ⟨n,rfl⟩; exact hl n
  have hle (n : ℕ) := csInf_le (s := Set.range f) ⟨a,h⟩ (Set.mem_range_self n)
  refine ⟨le_csInf (Set.range_nonempty f) h, (hle 0).trans (hu 0), fun β hab => ?_⟩
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hab
  exact ⟨f n, hv n, (hle (n+1)).trans_lt (hd n), hn⟩

end Erdos837
