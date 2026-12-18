import Erdos837.Intervals.Base

/-!
# Monotonicity and influence bounds

The unconstrained operation `Φ` preserves finite graph values by substitution.
Its restriction `Ψ` has uniform one-sided coordinate slopes. Later we identify
the two operations wherever the root dominates its children.
-/

noncomputable section
namespace Erdos837.Intervals
open Split (Vec)

def Φ (d p q : ℝ) := sSup (eval d p q '' weights (Fin 7))

def Ψ (d p q : ℝ) := sSup (eval d p q '' restricted)

variable {d D p P q Q : ℝ}

theorem finite_op (hd : IsValue d) (hp : IsValue p) (hq : IsValue q) :
    IsValue (Φ d p q) := by
  let b : Vec 7 := ![p,q,d,0,0,0,0]
  have hb : ∀ i, IsValue (b i) := by
    intro i
    fin_cases i <;> simp [b,hd,hp,hq,zero_value]
  have he : decorated poly b = eval d p q := by
    ext w
    simp [decorated,b,Fin.sum_univ_seven,eval]
    ring
  refine (decoration_value poly_graph hb (S := eval d p q '' weights (Fin 7)) ?_).1
  intro y
  rw [he]
  rfl

theorem compact_restricted : IsCompact restricted := by
  refine (compact_weights (Fin 7)).inter_right ?_
  exact (isClosed_le continuous_const (continuous_apply 2)).inter
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le (continuous_apply 0) continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          (isClosed_le (continuous_apply 1) continuous_const))))

private theorem attained (d p q : ℝ) {S : Set (Vec 7)} (hc : IsCompact S)
    (hn : S.Nonempty) :
    ∃ w ∈ S, sSup (eval d p q '' S) = eval d p q w ∧
      ∀ v ∈ S, eval d p q v ≤ sSup (eval d p q '' S) := by
  have he : Continuous (eval d p q) := by unfold eval poly core; fun_prop
  obtain ⟨w,hw,hm⟩ := hc.exists_isMaxOn hn he.continuousOn
  have h : IsGreatest (eval d p q '' S) (eval d p q w) := by
    refine ⟨⟨w,hw,rfl⟩, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  exact ⟨w,hw,h.csSup_eq,fun _ hv => h.csSup_eq.symm ▸ hm hv⟩

theorem full_max (d p q : ℝ) :
    ∃ w ∈ weights (Fin 7), Φ d p q = eval d p q w ∧
      ∀ v ∈ weights (Fin 7), eval d p q v ≤ Φ d p q :=
  attained d p q (compact_weights _) (weights_nonempty 0)

theorem local_max (d p q : ℝ) :
    ∃ w ∈ restricted, Ψ d p q = eval d p q w ∧
      ∀ v ∈ restricted, eval d p q v ≤ Ψ d p q :=
  attained d p q compact_restricted ⟨_,trial_mem⟩

theorem restricted_le (d p q : ℝ) : Ψ d p q ≤ Φ d p q := by
  obtain ⟨w,hw,he,_⟩ := local_max d p q
  obtain ⟨_,_,_,hm⟩ := full_max d p q
  exact he.trans_le (hm _ hw.1)

theorem eval_mono (hd : d ≤ D) (hp : p ≤ P) (hq : q ≤ Q) {w : Vec 7}
    (hw : w ∈ weights (Fin 7)) : eval d p q w ≤ eval D P Q w := by
  unfold eval
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd
    (pow_nonneg (hw.1 _) _))) (mul_le_mul_of_nonneg_right hp (pow_nonneg (hw.1 _) _)))
    (mul_le_mul_of_nonneg_right hq (pow_nonneg (hw.1 _) _))

theorem full_mono (hd : d ≤ D) (hp : p ≤ P) (hq : q ≤ Q) :
    Φ d p q ≤ Φ D P Q := by
  obtain ⟨w,hw,he,_⟩ := full_max d p q
  obtain ⟨_,_,_,hm⟩ := full_max D P Q
  exact he.trans_le ((eval_mono hd hp hq hw).trans (hm w hw))

theorem mono (hd : d ≤ D) (hp : p ≤ P) (hq : q ≤ Q) :
    Ψ d p q ≤ Ψ D P Q := by
  obtain ⟨w,hw,he,_⟩ := local_max d p q
  obtain ⟨_,_,_,hm⟩ := local_max D P Q
  exact he.trans_le ((eval_mono hd hp hq hw.1).trans (hm w hw))

theorem lower (hd : d ≤ D) (hp : p ≤ P) (hq : q ≤ Q) :
    0.2^3*(D-d) + 0.034^3*(P-p) + 0.044^3*(Q-q) ≤ Ψ D P Q - Ψ d p q := by
  obtain ⟨w,hw,he,_⟩ := local_max d p q
  obtain ⟨_,_,_,hm⟩ := local_max D P Q
  have h := hm w hw
  unfold eval at he h
  linarith only [he,h,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw.2.1 3) (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw.2.2.1 3) (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw.2.2.2.2.1 3) (sub_nonneg.mpr hq)]

theorem upper (hd : d ≤ D) (hp : p ≤ P) (hq : q ≤ Q) :
    Ψ D P Q - Ψ d p q ≤ (D-d) + 0.036^3*(P-p) + 0.047^3*(Q-q) := by
  obtain ⟨w,hw,he,_⟩ := local_max D P Q
  obtain ⟨_,_,_,hm⟩ := local_max d p q
  have h := hm w hw
  unfold eval at he h
  linarith only [he,h,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw.1.1 2) (weight_le_one hw.1 2) 3)
      (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw.1.1 0) hw.2.2.2.1 3) (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw.1.1 1) hw.2.2.2.2.2 3) (sub_nonneg.mpr hq)]

end Erdos837.Intervals
