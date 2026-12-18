import Erdos837.Twin.Graphs
import Erdos837.Twin.Terminal

/-! # Exact graph interpretation, including optional finite caps -/

noncomputable section
namespace Erdos837.Twin
open Finset
open Split (Family Realizes profile Vec left mass decompose compose graft_graph left_nonneg
  weight_parts mass_nonneg)

theorem realize_step {G : Family} (hg : Realizes G) : Realizes (Stage G) := by
  classical
  obtain ⟨T, f, m, P, hp, rfl⟩ := hg
  refine ⟨Fin 6 ⊕ T, inferInstance, .inl 3, _, graft_graph m hp step_small step_zero, ?_⟩
  ext d y
  constructor
  · rintro ⟨z,x,v,c,a,p,r,b,hg,hf,hr,hd,hb,hl,rfl⟩
    let l : Vec 6 := ![c*r, c*b, v-c*b, d, z, x]
    have hn : ∀ i, 0 ≤ l i := by
      intro i
      have hc := hf.cn
      fin_cases i <;> simp [l] <;> first | positivity | linarith [hf.dn,hf.zn,hf.xn]
    have ht : (∑ i, l i) - l 0 + c = 1 := by
      simp [Fin.sum_univ_six,l]
      linarith [hf.total]
    obtain ⟨w, hw, hwx, he⟩ := compose (b := b) hp hg hf.cn hd hn ht rfl rfl
    refine ⟨w,hw,show left w 3 = d by rw [hwx]; rfl, ?_⟩
    rw [he]
    simp [stepK,stepX,stepV,l]
  · rintro ⟨w,hw,rfl,rfl⟩
    obtain ⟨a,p,r,b,hg,hr,hd,hb,hl,he⟩ := decompose m hp hw
    have hn := left_nonneg hw
    have ht := hw.2
    rw [weight_parts, Fin.sum_univ_six] at ht
    refine ⟨left w 4,left w 5,left w 1 + left w 2,mass w,a,p,r,b,hg,
      ⟨hn 3,hn 4,hn 5,add_nonneg (hn 1) (hn 2),mass_nonneg hw,?_⟩,
      hr,hd,hb,hl,he _ _ _⟩
    unfold left at *
    linarith

theorem realize_top {G : Family} (hg : Realizes G) : Realizes (Top G) := by
  classical
  obtain ⟨T, f, m, P, hp, rfl⟩ := hg
  refine ⟨Fin 7 ⊕ T, inferInstance, .inl 3, _, graft_graph m hp top_small top_zero, ?_⟩
  ext u y
  constructor
  · rintro ⟨b,z,x,v,c,d,p,r,a,hg,hf,hr,hd,hb,hl,rfl⟩
    let l : Vec 7 := ![c*r, c*a, v-c*a, u, b, z, x]
    have hn : ∀ i, 0 ≤ l i := by
      intro i
      have hc := hf.cn
      fin_cases i <;> simp [l] <;> first | positivity | linarith [hf.un,hf.bn,hf.zn,hf.xn]
    have ht : (∑ i, l i) - l 0 + c = 1 := by
      simp [Fin.sum_univ_seven,l]
      linarith [hf.total]
    obtain ⟨w, hw, hwx, he⟩ := compose (b := a) hp hg hf.cn hd hn ht rfl rfl
    refine ⟨w,hw,show left w 3 = u by rw [hwx]; rfl, ?_⟩
    rw [he]
    simp [topK,topX,topV,l]
  · rintro ⟨w,hw,rfl,rfl⟩
    obtain ⟨d,p,r,a,hg,hr,hd,hb,hl,he⟩ := decompose m hp hw
    have hn := left_nonneg hw
    have ht := hw.2
    rw [weight_parts, Fin.sum_univ_seven] at ht
    refine ⟨left w 4,left w 5,left w 6,left w 1 + left w 2,mass w,d,p,r,a,hg,
      ⟨hn 3,hn 4,hn 5,hn 6,add_nonneg (hn 1) (hn 2),mass_nonneg hw,?_⟩,
      hr,hd,hb,hl,he _ _ _⟩
    unfold left at *
    linarith

theorem chain_graph (n : ℕ) : Realizes (chain seed n) := by
  induction n with
  | zero => exact seed_graph
  | succ n ih => exact realize_step ih

theorem finite_scores (n : ℕ) {a : ℝ} (ha : IsValue a) :
    IsValue (sSup (Scores (chain seed n) a)) ∧
      IsGreatest (Scores (chain seed n) a) (sSup (Scores (chain seed n) a)) := by
  classical
  obtain ⟨T,f,m,P,hp,he⟩ := realize_top (chain_graph n)
  have : Nonempty T := ⟨m⟩
  let b := fun i : T ↦ if i = m then a else 0
  have hb (i : T) : IsValue (b i) := by
    by_cases h : i = m
    · simpa [b,h] using ha
    · simpa [b,h] using zero_value
  apply decoration_value hp hb
  intro y
  unfold Scores
  rw [he]
  constructor
  · rintro ⟨u,p,⟨w,hw,rfl,rfl⟩,rfl⟩
    exact ⟨w,hw,by simp [decorated,b,ite_mul]⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,_,⟨w,hw,rfl,rfl⟩,by simp [decorated,b,ite_mul]⟩

end Erdos837.Twin
