import Erdos837.Split.Precision

/-!
# Quadratic majorants for the selector

At a stationary weighting, polarization at a fixed comparison vector
evaluates the affine edit at a new argument. A global parabola turns
this term into a quadratic form in the eight outer masses.
-/

noncomputable section
namespace Erdos837.Split
open Certificate

def Jet.wide (j : Jet) (z : ℝ) :=
  j.a + j.b*(z-j.t) + (z-j.t)^2/4

def rough : Jet := ⟨-0.21, 0.040106, 0.0011⟩

private theorem right_parabola {d p r b z : ℝ} (h : LineData d p r b) (hz : -0.2 ≤ z) :
    line d p r b z ≤ 0.040102 + 0.001*(z+0.209) + (z+0.209)^2/4 := by
  have he := line_le_bonus h.rn h.bn d p z
  rcases le_total z (-0.18) with h₁ | h₁
  · have hh := he.trans (short_bound h.bound (by unfold q; linarith) h₁)
    unfold W q at hh
    linarith only [hh, sub_nonneg.mpr hz, sq_nonneg (z+0.2),
      mul_nonneg (sq_nonneg (z+0.2)) (sub_nonneg.mpr h₁)]
  rcases le_total z 0.05 with h₂|h₂
  · have hh := he.trans (long_bound h.bound (by unfold q; linarith) h₂)
    unfold W q at hh
    linarith only [hh, sub_nonneg.mpr h₁, sq_nonneg (z+0.18),
      mul_nonneg (sq_nonneg (z+0.18)) (sub_nonneg.mpr h₂)]
  rcases le_total z 2 with h₃|h₃
  · have hh := he.trans (right_bound h.bound h₂)
    linarith only [hh, sub_nonneg.mpr h₂, sq_nonneg (z-0.05),
      mul_nonneg (sq_nonneg (z-0.05)) (sub_nonneg.mpr h₃)]
  · have hh := far_bound (b := b) h.bound h.rn h.rd h₃
    unfold W at hh
    linarith

private theorem outer_parabola {d p r b z : ℝ} {j : Jet} (h : LineData d p r b)
    (ht : j.t ≤ -0.209) (ha : 0.040102 ≤ j.a) (hb : 0.001 ≤ j.b)
    (hb' : j.b ≤ 0.0012) (hz : ¬ Zone z) :
    line d p r b z ≤ j.wide z := by
  unfold Jet.wide
  rcases le_total z hi with hz'|hz'
  · have hl : z ≤ -0.245 := le_of_not_ge (fun h => hz ⟨h,hz'⟩)
    have hh := (line_le_bonus h.rn h.bn d p z).trans <|
      (add_le_add_right (bonus_mono (add_le_add_right hl d)) p).trans <|
      short_bound h.bound (by norm_num [q]) (by norm_num)
    unfold W q at hh
    have hc : j.b^2 ≤ 0.0012^2 := by nlinarith
    linarith only [hh,hc,ha,sq_nonneg (z-j.t+2*j.b)]
  · have hr := right_parabola h hz'
    unfold hi at hz'
    have h₁ : 0 ≤ z+0.209 := by linarith
    have h₂ : z+0.209 ≤ z-j.t := by linarith
    linarith only [hr,ha,mul_le_mul hb h₂ h₁ (by linarith : 0 ≤ j.b),
      pow_le_pow_left₀ h₁ h₂ 2]

theorem rough_line {d p r b : ℝ} (h : LineData d p r b) (z : ℝ) :
    line d p r b z ≤ rough.wide z := by
  by_cases hz : Zone z
  · obtain ⟨hl,hh⟩ := hz
    unfold lo at hl
    unfold hi at hh
    have he := (line_le_bonus h.rn h.bn d p z).trans <|
      short_bound h.bound (by unfold q; linarith) (by linarith)
    unfold W q at he
    dsimp [Jet.wide,rough]
    linarith only [he, sq_nonneg (z+0.21),sq_nonneg (z+0.2101),
      mul_nonneg (sq_nonneg (z+0.21)) (sub_nonneg.mpr hh)]
  exact outer_parabola h (by norm_num [rough]) (by norm_num [rough])
    (by norm_num [rough]) (by norm_num [rough]) hz

theorem sharp_line {G : Family} (hg : Terminal G) {m : ℕ} {d p r b : ℝ}
    (hp : chain G (m+23) d p) (h : LineData d p r b) (z : ℝ) :
    line d p r b z ≤ j00.wide z + 1/10^29 := by
  by_cases hz : Zone z
  · have hh := (line_le_bonus h.rn h.bn d p z).trans ((sharp_profile hg m).upper hp hz)
    unfold Jet.quad at hh
    unfold Jet.wide
    linarith only [hh, sq_nonneg (z-j00.t)]
  · have he : line d p r b z ≤ j00.wide z := outer_parabola h
      (by norm_num [j00]) (by norm_num [j00]) (by norm_num [j00,x00])
      (by norm_num [j00,x00]) hz
    linarith

end Erdos837.Split
