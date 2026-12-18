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

private theorem armB_table : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    (b0 = true → b1 = true → b3 = false → False) →
    (b0 = true → b2 = true → b5 = false → False) →
    (b0 = true → b3 = true → b1 = false → b4 = false → False) →
    (b0 = true → b4 = true → b3 = false → b6 = false → False) →
    (b0 = true → b5 = true → b2 = false → b6 = false → False) →
    (b0 = true → b6 = true → b4 = false → b5 = false → False) →
    (b1 = true → b2 = true → b3 = false → b4 = false → False) →
    (b1 = true → b3 = true → b0 = false → b2 = false → False) →
    (b1 = true → b4 = true → b2 = false → b5 = false → False) →
    (b1 = true → b5 = true → b4 = false → b6 = false → False) →
    (b1 = true → b6 = true → b5 = false → False) →
    (b2 = true → b3 = true → b1 = false → b6 = false → False) →
    (b2 = true → b4 = true → b1 = false → b6 = false → False) →
    (b2 = true → b5 = true → b0 = false → False) →
    (b2 = true → b6 = true → b3 = false → b4 = false → False) →
    (b3 = true → b4 = true → b0 = false → b5 = false → False) →
    (b3 = true → b5 = true → b4 = false → b6 = false → False) →
    (b3 = true → b6 = true → b2 = false → b5 = false → False) →
    (b4 = true → b5 = true → b1 = false → b3 = false → False) →
    (b4 = true → b6 = true → b0 = false → b2 = false → False) →
    (b5 = true → b6 = true → b0 = false → b1 = false → b3 = false → False) →
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = false ∧ b6 = false) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = true) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = true) ∨
    (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧ b5 = true ∧ b6 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = true) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = true ∧ b6 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = true ∧ b6 = true) ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = false) ∨
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧ b5 = true ∧ b6 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true) ∨
    (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true) ∨
    (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true) := by
  decide +kernel

theorem armB_cases {w : Vec 7} (hm : Peak armB (fun _ ↦ 0) w) :
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 = 0 ∧ w 6 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 = 0 ∧ w 4 ≠ 0 ∧ w 5 = 0 ∧ w 6 ≠ 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 = 0) ∨
    (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 = 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 = 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 = 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 = 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) ∨
    (w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 ∧ w 3 ≠ 0 ∧ w 4 ≠ 0 ∧ w 5 ≠ 0 ∧ w 6 ≠ 0) := by
  have ht := armB_table (decide (w 0 ≠ 0)) (decide (w 1 ≠ 0)) (decide (w 2 ≠ 0))
    (decide (w 3 ≠ 0)) (decide (w 4 ≠ 0)) (decide (w 5 ≠ 0))
    (decide (w 6 ≠ 0))
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at ht
  apply ht
  · intro h1 h2 z3
    apply hm.nonflat armB_polar 0 1 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z3]
  · intro h1 h2 z5
    apply hm.nonflat armB_polar 0 2 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z5]
  · intro h1 h2 z1 z4
    apply hm.nonflat armB_polar 0 3 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z1, z4]
  · intro h1 h2 z3 z6
    apply hm.nonflat armB_polar 0 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z3, z6]
  · intro h1 h2 z2 z6
    apply hm.nonflat armB_polar 0 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z2, z6]
  · intro h1 h2 z4 z5
    apply hm.nonflat armB_polar 0 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z4, z5]
  · intro h1 h2 z3 z4
    apply hm.nonflat armB_polar 1 2 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z3, z4]
  · intro h1 h2 z0 z2
    apply hm.nonflat armB_polar 1 3 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z0, z2]
  · intro h1 h2 z2 z5
    apply hm.nonflat armB_polar 1 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z2, z5]
  · intro h1 h2 z4 z6
    apply hm.nonflat armB_polar 1 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z4, z6]
  · intro h1 h2 z5
    apply hm.nonflat armB_polar 1 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z5]
  · intro h1 h2 z1 z6
    apply hm.nonflat armB_polar 2 3 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z1, z6]
  · intro h1 h2 z1 z6
    apply hm.nonflat armB_polar 2 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z1, z6]
  · intro h1 h2 z0
    apply hm.nonflat armB_polar 2 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z0]
  · intro h1 h2 z3 z4
    apply hm.nonflat armB_polar 2 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z3, z4]
  · intro h1 h2 z0 z5
    apply hm.nonflat armB_polar 3 4 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z0, z5]
  · intro h1 h2 z4 z6
    apply hm.nonflat armB_polar 3 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z4, z6]
  · intro h1 h2 z2 z5
    apply hm.nonflat armB_polar 3 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z2, z5]
  · intro h1 h2 z1 z3
    apply hm.nonflat armB_polar 4 5 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z1, z3]
  · intro h1 h2 z0 z2
    apply hm.nonflat armB_polar 4 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z0, z2]
  · intro h1 h2 z0 z1 z3
    apply hm.nonflat armB_polar 5 6 (by decide) h1 h2
    · intro t; rfl
    · norm_num [armB,shift]
    · norm_num [armBD,shift, z0, z1, z3]

end Erdos837.Split.Certificate
