import Erdos837.Split.Cores

/-!
Support classification by pair coverage. The Boolean proof only concerns
the possible zero patterns. Each excluded pair is justified separately
by the affine mass-transfer lemma.
-/

namespace Erdos837.Split.Certificate
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 8192

private theorem armA_table : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (b0 = true → b1 = true → b4 = false → False) →
    (b0 = true → b2 = true → b3 = false → b4 = false → False) →
    (b0 = true → b3 = true → b2 = false → b5 = false → False) →
    (b0 = true → b4 = true → b1 = false → b2 = false → False) →
    (b0 = true → b5 = true → b3 = false → b7 = false → False) →
    (b0 = true → b6 = true → b7 = false → False) →
    (b0 = true → b7 = true → b5 = false → b6 = false → False) →
    (b1 = true → b2 = true → b7 = false → False) →
    (b1 = true → b3 = true → b4 = false → b5 = false → False) →
    (b1 = true → b4 = true → b0 = false → b3 = false → False) →
    (b1 = true → b5 = true → b3 = false → b6 = false → False) →
    (b1 = true → b6 = true → b5 = false → b7 = false → False) →
    (b1 = true → b7 = true → b2 = false → b6 = false → False) →
    (b2 = true → b3 = true → b0 = false → b6 = false → False) →
    (b2 = true → b4 = true → b0 = false → b7 = false → False) →
    (b2 = true → b5 = true → b6 = false → False) →
    (b2 = true → b6 = true → b3 = false → b5 = false → False) →
    (b2 = true → b7 = true → b1 = false → b4 = false → False) →
    (b3 = true → b4 = true → b1 = false → b7 = false → False) →
    (b3 = true → b5 = true → b0 = false → b1 = false → False) →
    (b3 = true → b6 = true → b2 = false → b7 = false → False) →
    (b3 = true → b7 = true → b4 = false → b6 = false → False) →
    (b4 = true → b5 = true → b6 = false → b7 = false → False) →
    (b4 = true → b6 = true → b5 = false → False) →
    (b4 = true → b7 = true → b2 = false → b3 = false → b5 = false → False) →
    (b5 = true → b6 = true → b1 = false → b2 = false → b4 = false → False) →
    (b5 = true → b7 = true → b0 = false → b4 = false → False) →
    (b6 = true → b7 = true → b0 = false → b1 = false → b3 = false → False) →
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = true ∧ b6 = false ∧ b7 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = false ∧ b7 = true) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = true) ∨
    (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = true) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = true ∧ b6 = false ∧ b7 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = true ∧ b7 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧ b7 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = true ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧ b7 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = true ∧ b6 = false ∧ b7 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) := by
  decide +kernel

theorem armA_cases {w : Vec 8} (hm : Peak armA (fun _ ↦ 0) w) :
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 = 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 = 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 = 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0 ∧ w 7 ≠ 0) := by
  have ht := armA_table (decide (w 0 ≠ 0)) (decide (w 1 ≠ 0)) (decide (w 2 ≠ 0))
    (decide (w 3 ≠ 0)) (decide (w 4 ≠ 0)) (decide (w 5 ≠ 0))
    (decide (w 6 ≠ 0)) (decide (w 7 ≠ 0))
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at ht
  apply ht
  · intro h1 h2 z4
    apply hm.nonflat armA_polar 0 1 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z4]
  · intro h1 h2 z3 z4
    apply hm.nonflat armA_polar 0 2 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z3, z4]
  · intro h1 h2 z2 z5
    apply hm.nonflat armA_polar 0 3 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z2, z5]
  · intro h1 h2 z1 z2
    apply hm.nonflat armA_polar 0 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z1, z2]
  · intro h1 h2 z3 z7
    apply hm.nonflat armA_polar 0 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z3, z7]
  · intro h1 h2 z7
    apply hm.nonflat armA_polar 0 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z7]
  · intro h1 h2 z5 z6
    apply hm.nonflat armA_polar 0 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z5, z6]
  · intro h1 h2 z7
    apply hm.nonflat armA_polar 1 2 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z7]
  · intro h1 h2 z4 z5
    apply hm.nonflat armA_polar 1 3 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z4, z5]
  · intro h1 h2 z0 z3
    apply hm.nonflat armA_polar 1 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z0, z3]
  · intro h1 h2 z3 z6
    apply hm.nonflat armA_polar 1 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z3, z6]
  · intro h1 h2 z5 z7
    apply hm.nonflat armA_polar 1 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z5, z7]
  · intro h1 h2 z2 z6
    apply hm.nonflat armA_polar 1 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z2, z6]
  · intro h1 h2 z0 z6
    apply hm.nonflat armA_polar 2 3 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z0, z6]
  · intro h1 h2 z0 z7
    apply hm.nonflat armA_polar 2 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z0, z7]
  · intro h1 h2 z6
    apply hm.nonflat armA_polar 2 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z6]
  · intro h1 h2 z3 z5
    apply hm.nonflat armA_polar 2 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z3, z5]
  · intro h1 h2 z1 z4
    apply hm.nonflat armA_polar 2 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z1, z4]
  · intro h1 h2 z1 z7
    apply hm.nonflat armA_polar 3 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z1, z7]
  · intro h1 h2 z0 z1
    apply hm.nonflat armA_polar 3 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z0, z1]
  · intro h1 h2 z2 z7
    apply hm.nonflat armA_polar 3 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z2, z7]
  · intro h1 h2 z4 z6
    apply hm.nonflat armA_polar 3 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z4, z6]
  · intro h1 h2 z6 z7
    apply hm.nonflat armA_polar 4 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z6, z7]
  · intro h1 h2 z5
    apply hm.nonflat armA_polar 4 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z5]
  · intro h1 h2 z2 z3 z5
    apply hm.nonflat armA_polar 4 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z2, z3, z5]
  · intro h1 h2 z1 z2 z4
    apply hm.nonflat armA_polar 5 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z1, z2, z4]
  · intro h1 h2 z0 z4
    apply hm.nonflat armA_polar 5 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z0, z4]
  · intro h1 h2 z0 z1 z3
    apply hm.nonflat armA_polar 6 7 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armA,shift]
    · norm_num [armAD,shift, z0, z1, z3]

end Erdos837.Split.Certificate
