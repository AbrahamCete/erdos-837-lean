import Erdos837.Basic

/-!
# Comparing a cubic maximum with a quadratic form

For a homogeneous cubic `F` write `D y x` for one third of its
directional derivative at `x` in direction `y`. At a maximum in the
relative interior of a face, any vector `y` supported on that face
with coordinate sum one satisfies `F x ≤ D y x`. The latter need not
be a probability vector. We also choose a maximum of least support;
an affine transfer of mass between two positive entries is impossible.
-/

noncomputable section
namespace Erdos837.Split
open Finset Filter Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def support (x : Vec n) : Finset (Fin n) := univ.filter (x · ≠ 0)

def Polar (F : Vec n → ℝ) (D : Vec n → Vec n → ℝ) : Prop :=
  ∀ x y : Vec n, ∀ a b : ℝ,
    F (fun i ↦ a*x i + b*y i) =
      a^3*F x + 3*a^2*b*D y x + 3*a*b^2*D x y + b^3*F y

structure Peak (F g : Vec n → ℝ) (x : Vec n) : Prop where
  wt : x ∈ weights (Fin n)
  cut : g x ≤ 0.95
  max : ∀ ⦃y⦄, y ∈ weights (Fin n) → g y ≤ 0.95 → F y ≤ F x
  minimal : ∀ ⦃y⦄, y ∈ weights (Fin n) → g y ≤ 0.95 → F x ≤ F y →
    (support x).card ≤ (support y).card

theorem peak_exists {F g : Vec n → ℝ} (hf : Continuous F) (hg : Continuous g)
    {w : Vec n} (hw : w ∈ weights (Fin n)) (hc : g w ≤ 0.95) :
    ∃ x, Peak F g x ∧ F w ≤ F x := by
  classical
  let S := weights (Fin n) ∩ {y | g y ≤ 0.95}
  have hs : IsCompact S := (compact_weights _).inter_right
    (isClosed_le hg continuous_const)
  obtain ⟨y,hy,hm⟩ := hs.exists_isMaxOn ⟨w, hw,hc⟩ hf.continuousOn
  have he : ∃ k, ∃ z ∈ S, F y ≤ F z ∧ (support z).card = k :=
    ⟨_,y,hy,le_rfl,rfl⟩
  obtain ⟨x,hx,hxy,hk⟩ := Nat.find_spec he
  refine ⟨x, ⟨hx.1,hx.2,?_,?_⟩, (hm (show w ∈ S from ⟨hw,hc⟩)).trans hxy⟩
  · intro z hz hc'
    exact (hm (show z ∈ S from ⟨hz,hc'⟩)).trans hxy
  · intro z hz hc' h
    rw [hk]
    exact Nat.find_min' he ⟨z,⟨hz,hc'⟩,hxy.trans h,rfl⟩

theorem Peak.compare {F g : Vec n → ℝ} {D : Vec n → Vec n → ℝ}
    {x : Vec n} (h : Peak F g x) (hg : Continuous g) (hc : g x < 0.95)
    (hp : Polar F D) (y : Vec n) (hy : ∑ i, y i = 1)
    (hz : ∀ i, x i = 0 → y i = 0) : F x ≤ D y x := by
  let f (z : ℝ) (i : Fin n) := (1+z)*x i + (-z)*y i
  have hf : Continuous f := by unfold f; fun_prop
  have eq : f 0 = x := by ext; simp [f]
  have hcut : ∀ᶠ z in 𝓝 (0 : ℝ), g (f z) < 0.95 :=
    ((hg.comp hf).tendsto 0).eventually_lt_const (by simpa [eq] using hc)
  have he : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ i, 0 ≤ f z i := by
    refine eventually_all.mpr fun i => ?_
    by_cases h₀ : x i = 0
    · exact Eventually.of_forall fun z => by simp [f,h₀,hz i h₀]
    · have hpos := lt_of_le_of_ne (h.wt.1 i) (Ne.symm h₀)
      exact ((continuous_apply i |>.comp hf).tendsto 0).eventually_const_le
        (by simpa [eq] using hpos)
  let p (z : ℝ) := (3+3*z+z^2)*F x - 3*(1+z)^2*D y x + 3*(1+z)*z*D x y - z^2*F y
  have hlim : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) :=
    (show Continuous p by unfold p; fun_prop).continuousWithinAt
  have hl : p 0 ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      hcut.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h₁ h₂ (h₃ : 0 < z)
    have hsum : ∑ i, f z i = 1 := by
      unfold f
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.wt.2, hy]
      ring
    have hm := h.max (y := f z) ⟨h₁,hsum⟩ h₂.le
    have hmul : z*p z = F (f z) - F x := by
      unfold f p
      rw [hp]
      ring
    exact nonpos_of_mul_nonpos_right (hmul.trans_le (sub_nonpos.mpr hm)) h₃
  unfold p at hl
  linarith

def shift (i j k : Fin n) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)

private theorem shifted_endpoint {i j : Fin n} (hne : i ≠ j) {x : Vec n}
    (hx : x ∈ weights (Fin n)) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    let y := fun k ↦ x k + (-x i)*shift i j k
    y ∈ weights (Fin n) ∧ (support y).card < (support x).card := by
  dsimp only
  have he : x i + (-x i)*shift i j i = 0 := by simp [shift,hne]
  refine ⟨⟨fun k => ?_,?_⟩,card_lt_card ?_⟩
  · by_cases hk : k = i
    · subst k; exact he.ge
    by_cases hkj : k = j
    · subst k; simp [shift,hne.symm]; linarith [hx.1 i,hx.1 j]
    simpa [shift,hk,hkj] using hx.1 k
  · rw [sum_add_distrib, ← mul_sum, hx.2]
    simp [shift,sum_sub_distrib]
  · rw [ssubset_def]
    constructor
    · intro k hk
      simp only [support,mem_filter,mem_univ,true_and] at *
      intro h
      have hki : k ≠ i := fun e => hi (e ▸ h)
      have hkj : k ≠ j := fun e => hj (e ▸ h)
      exact hk (by simp [shift,hki,hkj,h])
    · intro h
      exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hi⟩))).2 he

theorem Peak.nonflat {F g : Vec n → ℝ} {D : Vec n → Vec n → ℝ} {x : Vec n}
    (h : Peak F g x) (hp : Polar F D) (i j : Fin n) (hne : i ≠ j)
    (hi : x i ≠ 0) (hj : x j ≠ 0)
    (hg : ∀ t : ℝ, g (fun k ↦ x k + t*shift i j k) = g x)
    (h₁ : F (shift i j) = 0) (h₂ : D x (shift i j) = 0) : False := by
  let w (t : ℝ) := fun k ↦ x k + t*shift i j k
  have hlin (t : ℝ) : F (w t) = F x + 3*t*D (shift i j) x := by
    simpa [w,h₁,h₂] using hp x (shift i j) 1 t
  have hh (t : ℝ) (hw : w t ∈ weights (Fin n) ∧ (support (w t)).card < (support x).card) :
      3*t*D (shift i j) x < 0 := by
    have ht : F (w t) < F x := lt_of_not_ge fun h' => hw.2.not_ge
      (h.minimal hw.1 ((hg t).trans_le h.cut) h')
    rw [hlin] at ht
    linarith
  have hleft := hh (-x i) (shifted_endpoint hne h.wt hi hj)
  have he : w (x j) = fun k ↦ x k + (-x j)*shift j i k := by
    ext k; unfold w shift; ring
  have hright := hh (x j) (by rw [he]; exact shifted_endpoint hne.symm h.wt hj hi)
  rcases le_total (D (shift i j) x) 0 with hd|hd
  · exact hleft.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith [h.wt.1 i]) hd)
  · exact hright.not_ge (mul_nonneg (by linarith [h.wt.1 j]) hd)

end Erdos837.Split
