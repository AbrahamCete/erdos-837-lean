import Erdos837.Twin.Localization

/-! # Exact transmission at the selector and quantitative influence -/

noncomputable section
namespace Erdos837.Twin
open Split (Family bonus bonus_eq angle gain)

variable {G H : Family} {u b z x v c a m d p y : ℝ}

theorem top_attain (hg : Good G) (hf : Outer u b z x v c)
    (ht : Transmits u x v c) (h : G d p) :
    Top G u (outer u b z x v c + c^3*(p+bonus (d+angle x v c))) := by
  obtain ⟨r,hr,hrd,hw,hp⟩ := reach (hg.bound h) ht.pos hf.vn ht.split ht.next
  exact ⟨b,z,x,v,c,d,p,r,r,h,hf,hr,hrd,hr,hw,by rw [hp]⟩

theorem plain_trial (h : Good G) : ∃ y ∈ Scores (Stage G) 0, A₀ < y := by
  obtain ⟨d,p,hd,hp⟩ := h.trial
  have hf : Feasible 0.208786 0.173284 0.205536532 0.171301468 0.241092 := by
    constructor <;> norm_num
  have ha : Active 0.208786 0.173284 0.205536532 0.171301468 0.241092 := by
    constructor <;> norm_num [abs_le,Zone,angle]
  have ho : Outer 0.026864 0.232311 0.170262 0.181441 0.143399 0.245723 := by
    constructor <;> norm_num
  have ht : Transmits 0.026864 0.181441 0.143399 0.245723 := by
    constructor <;> norm_num [Zone,angle]
  have he : angle 0.205536532 0.171301468 0.241092 = R := by norm_num [angle,R]
  refine ⟨_,⟨_,_,top_attain h.stage ho ht (step_attain h hf ha hd),rfl⟩,?_⟩
  rw [he, bonus_eq (by norm_num [angle] : 0 ≤ (0.208786 : ℝ)+angle 0.181441 0.143399 0.245723)]
  unfold A₀ core outer angle
  unfold L at hp
  linarith

theorem capped_trial (h : Good G) (hl : A₀ ≤ a) : ∃ y ∈ Scores (Stage G) a, F₀ < y := by
  obtain ⟨d,p,hd,hp⟩ := h.trial
  have hf : Feasible 0.208645 0.173262 0.205632189 0.171401811 0.241059 := by
    constructor <;> norm_num
  have ha : Active 0.208645 0.173262 0.205632189 0.171401811 0.241059 := by
    constructor <;> norm_num [abs_le,Zone,angle]
  have ho : Outer 0.028845 0.233837 0.169642 0.179947 0.141356 0.246373 := by
    constructor <;> norm_num
  have ht : Transmits 0.028845 0.179947 0.141356 0.246373 := by
    constructor <;> norm_num [Zone,angle]
  have he : angle 0.205632189 0.171401811 0.241059 = R := by norm_num [angle,R]
  refine ⟨_,⟨_,_,top_attain h.stage ho ht (step_attain h hf ha hd),rfl⟩,?_⟩
  rw [he, bonus_eq (by norm_num [angle] : 0 ≤ (0.208645 : ℝ)+angle 0.179947 0.141356 0.246373)]
  unfold F₀ core outer angle
  unfold L at hp
  unfold A₀ at hl
  linarith

theorem top_trial (h : Good G) (hm : Mode a m) : ∃ y ∈ Scores (Stage G) a, m < y := by
  cases hm with
  | plain => exact plain_trial h
  | capped hl _ => exact capped_trial h hl

theorem top_active (h : Terminal G) (n : ℕ) (hm : Mode a m)
    (hy : y ∈ Scores (chain G (n+1)) a) :
    ∃ u b z x v c d p : ℝ, chain G (n+1) d p ∧ Outer u b z x v c ∧
      Transmits u x v c ∧
      y ≤ outer u b z x v c + c^3*(p+bonus (d+angle x v c)) + a*u^3 := by
  have aux : ∃ w ∈ Scores (chain G (n+1)) a, y ≤ w ∧ m ≤ w := by
    rcases le_total m y with h₁|h₁
    · exact ⟨_,hy,le_rfl,h₁⟩
    obtain ⟨w,hw,hl⟩ := top_trial (chain_good h n) hm
    exact ⟨_,hw,h₁.trans hl.le,hl.le⟩
  obtain ⟨_,⟨u,_,⟨b,z,x,v,c,d,p,r,w,hp,hf,hr,hd,hw,hv,rfl⟩,rfl⟩,hy',hm'⟩ := aux
  have ht := localize hm hf ⟨(chain_good h (n+1)).bound hp,hr,hd,hw⟩ (chain_tight h n hp) hv hm'
  exact ⟨u,b,z,x,v,c,d,p,hp,hf,ht,hy'.trans
    (add_le_add_left (add_le_add_right (Split.gain_le hf.cn hr hw) _) _)⟩

theorem compare_scores (h : Terminal G) {n : ℕ} (hm : Mode a m) {δ ε : ℝ}
    (hi : Improves (chain G (n+1)) H δ) (hg : Good H)
    (he : ∀ c : ℝ, 0.237 ≤ c → c ≤ 0.255 → ε ≤ c^3*δ)
    (hy : y ∈ Scores (chain G (n+1)) a) :
    ∃ w ∈ Scores H a, y+ε ≤ w := by
  obtain ⟨u,b,z,x,v,c,d,p,hp,hf,ht,hu⟩ := top_active h n hm hy
  obtain ⟨D,P,hD,hlt⟩ := hi ht.next hp
  refine ⟨_,⟨_,_,top_attain hg hf ht hD,rfl⟩,?_⟩
  linarith only [hu, he c ht.low ht.high, mul_le_mul_of_nonneg_left hlt (pow_nonneg hf.cn 3)]

theorem raise_cap (h : Terminal G) {n : ℕ} (hm : Mode a m) {a' : ℝ} (ha : a ≤ a')
    (hy : y ∈ Scores (chain G (n+1)) a) :
    ∃ w ∈ Scores (chain G (n+1)) a', y+0.019^3*(a'-a) ≤ w := by
  obtain ⟨u,b,z,x,v,c,d,p,hp,hf,ht,hu⟩ := top_active h n hm hy
  refine ⟨_,⟨_,_,top_attain (chain_good h (n+1)) hf ht hp,rfl⟩,?_⟩
  linarith only [hu, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) ht.un 3) (sub_nonneg.mpr ha)]

end Erdos837.Twin
