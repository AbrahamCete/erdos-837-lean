import Erdos837.Twin.Focus

/-! # The sharp selector enclosure at the first jet -/

noncomputable section
namespace Erdos837.Twin
open Certificate
open Split (Family bonus angle)

def lower : ℝ := 0.24258044662013306103908441028/6
def upper : ℝ := 0.24258044662013306103908441031/6

def price (u b z x v c : ℝ) := outer u b z x v c + c^3*j00.a

def multiplier (u b z x v c : ℝ) := x*b+u*b+b*z+x*v+c^2*(3*j00.a-j00.t*j00.b)

/-- Rational selector data and its value and first-order checks. -/
structure Center (u b z x v c : ℝ) : Prop where
  hu : |u-0.026841| ≤ 0.000001
  hb : |b-0.232290| ≤ 0.000001
  hz : |z-0.170270| ≤ 0.000001
  hx : |x-0.181460| ≤ 0.000001
  hv : |v-0.143429| ≤ 0.000001
  hc : |c-0.245710| ≤ 0.000001
  total : u+b+z+x+v+c=1
  next : v-x=c*j00.t
  lo : lower ≤ price u b z x v c - 1/10^30
  hi : price u b z x v c + 5*ρ + 1/10^30 ≤ upper
  gu : tiny (x*z+b*v+b*c-multiplier u b z x v c)
  gb : tiny (u*v+z*v+x*c+u*c+z*c-multiplier u b z x v c)
  gz : tiny (x*u+x*v+b*v+b*c-multiplier u b z x v c)
  gx : tiny (u*z+z*v+b*c+v*c-c^2*j00.b-multiplier u b z x v c)
  gv : tiny (u*b+x*z+b*z+x*c+c^2*j00.b-multiplier u b z x v c)

variable {u₀ b₀ z₀ x₀ v₀ c₀ u b z x v c : ℝ}

theorem Center.valid (h : Center u b z x v c) :
    Outer u b z x v c ∧ Transmits u x v c ∧ angle x v c = j00.t := by
  obtain ⟨hl,hh⟩ := abs_le.mp h.hu
  obtain ⟨hc,hc'⟩ := abs_le.mp h.hc
  have hp : 0 < c := by linarith
  have he : angle x v c = j00.t := (div_eq_iff hp.ne').mpr (h.next.trans (mul_comm _ _))
  refine ⟨⟨by linarith, by linarith [(abs_le.mp h.hb).1], by linarith [(abs_le.mp h.hz).1],
    by linarith [(abs_le.mp h.hx).1], by linarith [(abs_le.mp h.hv).1], hp.le,h.total⟩,
    ⟨by linarith,by linarith,by linarith,by linarith,
      by linarith [(abs_le.mp h.hx).1,(abs_le.mp h.hv).1],he.symm ▸ link00.zone⟩,he⟩

private theorem close {x y a : ℝ} (hx : |x-a| ≤ 0.00082) (hy : |y-a| ≤ 0.000001) :
    Near 0.0003 a y x := by
  obtain ⟨_,_⟩ := abs_le.mp hx
  obtain ⟨_,_⟩ := abs_le.mp hy
  rw [Near,abs_le]
  constructor <;> linarith

private theorem outer_taylor (h : Center u₀ b₀ z₀ x₀ v₀ c₀) (hf : Outer u b z x v c)
    (ha : Close u b z x v c) :
    outer u b z x v c + 0.034*(c-c₀)^2 + 0.0065*((v-v₀)-(x-x₀))^2 ≤
      outer u₀ b₀ z₀ x₀ v₀ c₀ +
      (x₀*z₀+b₀*v₀+b₀*c₀)*(u-u₀) + (u₀*v₀+z₀*v₀+x₀*c₀+u₀*c₀+z₀*c₀)*(b-b₀) +
      (x₀*u₀+x₀*v₀+b₀*v₀+b₀*c₀)*(z-z₀) + (u₀*z₀+z₀*v₀+b₀*c₀+v₀*c₀)*(x-x₀) +
      (u₀*b₀+x₀*z₀+b₀*z₀+x₀*c₀)*(v-v₀) + (x₀*b₀+u₀*b₀+b₀*z₀+x₀*v₀)*(c-c₀) := by
  have hu := close ha.hu h.hu
  have hb := close ha.hb h.hb
  have hz := close ha.hz h.hz
  have hx := close ha.hx h.hx
  have hv := close ha.hv h.hv
  have hc := close ha.hc h.hc
  have hn : (0:ℝ) ≤ 0.0003 := by norm_num
  have hq := Certificate.selector_psd (u-u₀) (b-b₀) (z-z₀) (x-x₀) (v-v₀) (c-c₀)
    (by linarith [h.total, hf.total])
  unfold outer
  linarith only [hq, triple hn hx hu hz, triple hn hu hb hv, triple hn hx hz hv,
    triple hn hb hz hv, triple hn hx hb hc, triple hn hu hb hc, triple hn hb hz hc,
    triple hn hx hv hc, sq_nonneg (u-u₀),sq_nonneg (z-z₀),sq_nonneg (c-c₀),
    sq_nonneg (x-x₀),sq_nonneg (v-v₀)]

private theorem residual {a a₀ t r : ℝ} (ha : |a-t| ≤ 0.00082)
    (hb : |a₀-t| ≤ 0.000001) (h : tiny r) : r*(a-a₀) ≤ ρ := by
  obtain ⟨_,_⟩ := abs_le.mp ha
  obtain ⟨_,_⟩ := abs_le.mp hb
  exact h.mul (by linarith) (by linarith)

theorem Center.majorize (h : Center u₀ b₀ z₀ x₀ v₀ c₀) (hf : Outer u b z x v c)
    (ht : Transmits u x v c) (ha : Close u b z x v c) :
    outer u b z x v c + c^3*j00.quad (angle x v c) ≤ price u₀ b₀ z₀ x₀ v₀ c₀ + 5*ρ := by
  have hq := outer_taylor h hf ha
  have hj : Admissible j00 := by constructor <;> norm_num [j00,d00,Zone]
  have he := jet_taylor (x := x) (v := v) hj ht.pos ht.high h.valid.1.cn
    (by linarith [(abs_le.mp h.hc).2]) h.next
  have hu := residual ha.hu h.hu h.gu
  have hb := residual ha.hb h.hb h.gb
  have hz := residual ha.hz h.hz h.gz
  have hx := residual ha.hx h.hx h.gx
  have hv := residual ha.hv h.hv h.gv
  have hl := congrArg (fun y : ℝ => multiplier u₀ b₀ z₀ x₀ v₀ c₀ * y)
    (hf.total.trans h.total.symm)
  unfold multiplier at hu hb hz hx hv hl
  unfold price
  linarith only [hq,he,hu,hb,hz,hx,hv,hl]

theorem center : ∃ u b z x v c : ℝ, Center u b z x v c := by
  refine ⟨0.0268409293494331861045783027704386185042,
    0.2322895608576499558591312745279529060338,
    0.1702701218392438493875818765060598426139,
    0.1814601699314957964542845465467551934526,
    0.1434291924898106632830035737356212241097,
    0.2457100255323665489114204259131722152858,?_⟩
  constructor <;> norm_num [j00,d00,abs_le,lower,upper,price,outer,multiplier,tiny,ρ]

theorem plain_lower {G : Family} (h : Terminal G) (n : ℕ) :
    ∃ y ∈ Scores (chain G (n+18)) 0, lower ≤ y := by
  obtain ⟨u,b,z,x,v,c,hy⟩ := center
  obtain ⟨hf,ht,he⟩ := hy.valid
  obtain ⟨d,p,hd,hp⟩ := (sharp_profile h n).lower
  refine ⟨_,⟨_,_,top_attain (chain_good h (n+18)) hf ht hd,rfl⟩,?_⟩
  have hc : c^3 ≤ 1 := (pow_le_pow_left₀ hf.cn ht.high 3).trans (by norm_num)
  rw [he]
  have hl := hy.lo
  unfold price at hl
  linarith only [hl,hc,mul_le_mul_of_nonneg_left hp (pow_nonneg hf.cn 3)]

theorem plain_upper {G : Family} (h : Terminal G) {n : ℕ} {y : ℝ}
    (hy : y ∈ Scores (chain G (n+18)) 0) : y ≤ upper := by
  rcases le_total y A₀ with h₁|h₁
  · exact h₁.trans (by norm_num [A₀,upper])
  obtain ⟨u,b,z,x,v,c,d,p,hp,hf,ht,hu⟩ := top_active h (n+17) .plain hy
  rw [zero_mul,add_zero] at hu
  have hj := (sharp_profile h n).upper hp ht.next
  have hb := hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left hj (pow_nonneg hf.cn 3)) _)
  have hc := focus hf ht (h₁.trans hb)
  obtain ⟨u₀,b₀,z₀,x₀,v₀,c₀,h₀⟩ := center
  have hc' : c^3 ≤ 1 := (pow_le_pow_left₀ hf.cn ht.high 3).trans (by norm_num)
  linarith only [hb,hc',h₀.majorize hf ht hc,h₀.hi]

end Erdos837.Twin
