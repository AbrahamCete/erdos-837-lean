import Erdos837.Split.Realization

/-! # Exact images of the finite split-edge graphs -/

noncomputable section
namespace Erdos837.Split
open Finset

theorem Realizes.stage {G : Family} (hg : Realizes G) : Realizes (Stage G) := by
  classical
  obtain ⟨T, f, m, P, hp, rfl⟩ := hg
  refine ⟨Fin 6 ⊕ T, inferInstance, .inl 3, _, graft_graph m hp step_small step_zero, ?_⟩
  ext a y
  constructor
  · rintro ⟨v,c,u,s,d,p,r,b,hg,hf,hs,hv,hr,hd,hb,hl,rfl⟩
    let x : Vec 6 := ![c*r, c*b, s-c*b, a, v-s, u]
    have hn : ∀ i, 0 ≤ x i := by
      intro i
      have hc := hf.cn
      fin_cases i <;> simp [x] <;> first | positivity | linarith [hf.xn, hf.un]
    have ht : (∑ i, x i) - x 0 + c = 1 := by
      simp [Fin.sum_univ_six, x]
      linarith [hf.total]
    obtain ⟨w, hw, hwx, he⟩ := compose (b := b) hp hg hf.cn hd hn ht (by simp [x]) (by simp [x])
    refine ⟨w,hw,show left w 3 = a by rw [hwx]; rfl, ?_⟩
    rw [he]
    simp [stepK, stepX, stepV, x]
  · rintro ⟨w,hw,rfl,rfl⟩
    obtain ⟨d,p,r,b,hg,hr,hd,hb,hl,he⟩ := decompose m hp hw
    let x := left w
    have hn := left_nonneg hw
    have ht := hw.2
    rw [weight_parts, Fin.sum_univ_six] at ht
    refine ⟨x 1 + x 2 + x 4, mass w, x 5, x 1 + x 2, d,p,r,b, hg,
      ⟨hn 3, add_nonneg (add_nonneg (hn 1) (hn 2)) (hn 4), mass_nonneg hw,
        hn 5, ?_⟩, add_nonneg (hn 1) (hn 2), le_add_of_nonneg_right (hn 4),
      hr,hd,hb,hl, ?_⟩
    · change x 3 + _ + _ + _ = 1
      unfold x
      linarith
    · rw [he]
      change stepK x _ + _ = x 3 * _ * _ + _ + _
      unfold stepK stepX stepV x left
      ring

theorem chain_graph (n : ℕ) : Realizes (chain seed n) := by
  induction n with
  | zero => exact seed_graph
  | succ n ih => exact ih.stage

private theorem sum_nine (x : Vec 9) :
    ∑ i, x i = x 0 + (x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  rfl

theorem Realizes.top {G : Family} (hg : Realizes G) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (P : (T → ℝ) → ℝ), IsGraph P ∧
      ∀ y, Top G y ↔ ∃ w ∈ weights T, P w = y := by
  classical
  obtain ⟨T, f, m, P, hp, rfl⟩ := hg
  refine ⟨Fin 9 ⊕ T, inferInstance, inferInstance, _, graft_graph m hp top_small top_zero,
    fun y => ?_⟩
  constructor
  · rintro ⟨z,d,p,r,b,hz,hg,hr,hd,hb,hl,rfl⟩
    let x : Vec 9 :=
      ![C z*r, C z*b, z 5-C z*b, z 0, z 2, z 3, z 4, z 6, z 7]
    have hc : 0 ≤ C z := hz.1 1
    have hn : ∀ i, 0 ≤ x i := by
      intro i
      fin_cases i <;> simp [x] <;> first | positivity | exact hl | exact hz.1 _
    have ht : (∑ i, x i) - x 0 + C z = 1 := by
      simp [sum_nine,x,C]
      linarith [Fin.sum_univ_eight z, hz.2]
    obtain ⟨w, hw, _, he⟩ := compose (b := b) hp hg hc hd hn ht rfl rfl
    have hz' : collapse x (C z) = z := by
      funext i
      fin_cases i <;> simp [collapse,x,C]
    refine ⟨w,hw,?_⟩
    rw [he, selector_eq, topK, hz']
    simp [topX,topV,x,X,V]
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨d,p,r,b,hg,hr,hd,hb,hl,he⟩ := decompose m hp hw
    have hn := left_nonneg hw
    have ht := hw.2
    rw [weight_parts, sum_nine] at ht
    refine ⟨collapse (left w) (mass w), d,p,r,b, ⟨?_, ?_⟩, hg,hr,hd,hb,hl, ?_⟩
    · intro i
      fin_cases i <;> simp [collapse] <;>
        first | exact hn _ | exact mass_nonneg hw | exact add_nonneg (hn _) (hn _)
    · simp [Fin.sum_univ_eight,collapse]
      linarith
    · rw [he, selector_eq]
      rfl

end Erdos837.Split
