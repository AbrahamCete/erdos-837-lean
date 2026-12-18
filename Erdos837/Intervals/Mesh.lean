import Erdos837.Intervals.Reach

/-!
# Ordered meshes of attainable values

Only the endpoints and a bound on consecutive spacings are needed.
Concatenation corresponds to first changing all selected left-hand digits,
then changing the selected right-hand digits.
-/

namespace Erdos837.Intervals

inductive Mesh (S : ℝ → Prop) (δ : ℝ) : ℝ → ℝ → Prop
  | step {x y : ℝ} (hx : S x) (hy : S y) (hle : x ≤ y) (hgap : y-x ≤ δ) : Mesh S δ x y
  | append {x y z : ℝ} (left : Mesh S δ x y) (right : Mesh S δ y z) : Mesh S δ x z

namespace Mesh

variable {S T : ℝ → Prop} {δ η x y t : ℝ}

theorem right (h : Mesh S δ x y) : S y := by
  induction h with
  | step _ hy _ _ => exact hy
  | append _ _ _ ih => exact ih

theorem cover (h : Mesh S δ x y) (hl : x ≤ t) (hu : t ≤ y) :
    ∃ z, S z ∧ z ≤ t ∧ t-z ≤ δ := by
  induction h with
  | step hx _ _ hgap => exact ⟨_,hx,hl,by linarith⟩
  | @append a b c _ _ ih₁ ih₂ =>
    rcases le_total t b with hb | hb
    · exact ih₁ hl hb
    · exact ih₂ hb hu

theorem map (h : Mesh S δ x y) (f : ℝ → ℝ) (hf : ∀ a, S a → T (f a))
    (hm : Monotone f) (hg : ∀ a b, a ≤ b → b-a ≤ δ → f b - f a ≤ η) :
    Mesh T η (f x) (f y) := by
  induction h with
  | step ha hb hab hd => exact .step (hf _ ha) (hf _ hb) (hm hab) (hg _ _ hab hd)
  | append _ _ ih₁ ih₂ => exact ih₁.append ih₂

variable {k j : ℕ} {d z : ℝ}

theorem leftBranch (h : Mesh (Reach k (j+1)) δ x y) (hd : Seed j d)
    (hz : Reach k (j+1) z) :
    Mesh (Reach (k+1) j) (0.036^3*δ) (Ψ d x z) (Ψ d y z) := by
  apply h.map (fun a ↦ Ψ d a z) (fun _ ha => Reach.branch hd ha hz)
    (fun _ _ h => mono le_rfl h le_rfl)
  intro a b hab he
  linarith only [upper (le_refl d) hab (le_refl z),he]

theorem rightBranch (h : Mesh (Reach k (j+1)) δ x y) (hd : Seed j d)
    (hz : Reach k (j+1) z) :
    Mesh (Reach (k+1) j) (0.047^3*δ) (Ψ d z x) (Ψ d z y) := by
  apply h.map (fun a ↦ Ψ d z a) (fun _ ha => Reach.branch hd hz ha)
    (fun _ _ h => mono le_rfl le_rfl h)
  intro a b hab he
  linarith only [upper (le_refl d) (le_refl z) hab,he]

end Mesh

end Erdos837.Intervals
