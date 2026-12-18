import Erdos837.Split.Certificates.Cases2
import Erdos837.Split.Certificates.Outer0
import Erdos837.Split.Certificates.Outer1
import Erdos837.Split.Certificates.Outer2
import Erdos837.Split.Certificates.Outer3

/-! Combining the support cases with the quadratic certificates. -/

namespace Erdos837.Split
open Certificate
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem full_support {d p r b : ℝ} {w : Vec 8}
    (hm : TopPeak d p r b w) (hl : LineData d p r b) (hcut : C w < 0.95)
    (hhigh : W < selector (line d p r b 0) (r*b) w) : ∀ i, w i ≠ 0 := by
  by_contra hmiss
  apply hhigh.not_ge
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  rcases selector_cases hm with
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨_,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,_,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,_,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,_,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,_,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,_,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,_⟩ |
    ⟨_,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,_,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,_,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,_,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,_,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,_,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,_⟩ |
    ⟨_,_,h2,h3,h4,_,h6,h7⟩ |
    ⟨_,h1,_,h3,h4,h5,_,h7⟩ |
    ⟨_,h1,h2,_,h4,h5,h6,_⟩ |
    ⟨_,h1,h2,h3,_,h5,_,h7⟩ |
    ⟨_,h1,h2,h3,h4,_,h6,_⟩ |
    ⟨h0,_,_,h3,h4,h5,_,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,_,_,h7⟩ |
    ⟨h0,h1,_,_,h4,_,h6,h7⟩ |
    ⟨h0,h1,_,h3,_,h5,h6,_⟩ |
    ⟨h0,h1,_,h3,h4,h5,_,_⟩ |
    ⟨h0,h1,h2,_,_,_,h6,h7⟩ |
    ⟨h0,h1,h2,_,_,h5,_,h7⟩ |
    ⟨h0,h1,h2,_,h4,h5,_,_⟩ |
    ⟨h0,h1,h2,h3,_,_,h6,_⟩ |
    ⟨h0,h1,h2,h3,h4,_,_,_⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,_,_,h4,_,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,_,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,_,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨_,_,h2,h3,_,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,_,h5,h6,h7⟩ |
    ⟨_,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,_,_,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  · unfold selector C outer
    rw [h0,h1,h2,h3,h4,h5,h6,h7]
    norm_num [W]
  · unfold selector C outer
    rw [h1,h2,h3,h4,h5,h6,h7]
    norm_num [W]
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h3,h4,h5,h6,h7]
    simp
  · unfold selector C outer
    rw [h0,h1,h3,h4,h5,h6,h7]
    norm_num [W]
  · unfold selector C outer
    rw [h0,h1,h2,h4,h5,h6,h7]
    norm_num [W]
  · unfold selector C outer
    rw [h0,h1,h2,h3,h5,h6,h7]
    norm_num [W]
  · unfold selector C outer
    rw [h0,h1,h2,h3,h4,h6,h7]
    norm_num [W]
  · unfold selector C outer
    rw [h0,h1,h2,h3,h4,h5,h7]
    norm_num [W]
  · unfold selector C outer
    rw [h0,h1,h2,h3,h4,h5,h6]
    norm_num [W]
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h2,h3,h4,h5,h6,h7]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h3,h4,h5,h6,h7]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h4,h5,h6,h7]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h3,h5,h6,h7]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h3,h4,h6,h7]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h3,h4,h5,h7]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h3,h4,h5,h6]
    simp
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h2,h3,h4,h6,h7]
    simp
  · unfold selector C outer
    rw [h1,h3,h4,h5,h7]
    rw [h1,h3,h4,h5,h7] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 2) (z := w 6) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h1,h2,h4,h5,h6]
    rw [h1,h2,h4,h5,h6] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 3) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h1,h2,h3,h5,h7]
    rw [h1,h2,h3,h5,h7] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 4) (z := w 6) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h1,h2,h3,h4,h6]
    rw [h1,h2,h3,h4,h6] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 5) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h3,h4,h5,h7]
    apply le_of_eq; ring
  · exact outer_on_248 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_258 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h2,h3,h4,h7]
    apply le_of_eq; ring
  · unfold selector C outer
    rw [h0,h1,h4,h6,h7]
    rw [h0,h1,h4,h6,h7] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 3) (z := w 5) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h3,h5,h6]
    rw [h0,h1,h3,h5,h6] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 4) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h3,h4,h5]
    rw [h0,h1,h3,h4,h5] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 6) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h2,h6,h7]
    rw [h0,h1,h2,h6,h7] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 4) (z := w 5) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h2,h5,h7]
    rw [h0,h1,h2,h5,h7] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 4) (z := w 6) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h2,h4,h5]
    rw [h0,h1,h2,h4,h5] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 6) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h2,h3,h6]
    rw [h0,h1,h2,h3,h6] at hs
    have he := single_edge (hm.wt.1 4) (hm.wt.1 5) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · unfold selector C outer
    rw [h0,h1,h2,h3,h4]
    rw [h0,h1,h2,h3,h4] at hs
    have he := single_edge (hm.wt.1 5) (hm.wt.1 6) (z := w 7) (by linarith only [hs])
    norm_num [W]
    linarith only [he]
  · exact outer_on_1237 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_1248 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_1257 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_1268 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · apply step_face hl hm
    unfold outer core X V C rest
    rw [h0,h4,h6,h7]
    linarith only [mul_nonneg (hm.wt.1 3) (sq_nonneg (w 2-w 5))]
  · exact outer_on_2358 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_2378 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_2456 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_2457 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_2478 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_2568 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_2678 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_15678 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_24567 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_24568 hm hl hcut h0 h1 h2 h4 h5 h6 h7
  · exact outer_on_24578 hm hl hcut h0 h2 h3 h5 h6 h7
  · exact outer_on_34678 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_45678 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_124578 hm hl hcut h2 h3 h5 h6 h7
  · exact outer_on_125678 hm hl hcut h0 h2 h3 h5 h6 h7
  · exact outer_on_134678 hm hl hcut h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_145678 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_234568 hm hl hcut h0 h1 h4 h5 h6 h7
  · exact outer_on_234678 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_245678 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_345678 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_1234678 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_1245678 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact outer_on_1345678 hm hl hcut h0 h1 h2 h3 h4 h5 h6 h7
  · exact outer_on_2345678 hm hl hcut h0 h2 h3 h4 h5 h6 h7
  · exact (hmiss (by intro i; fin_cases i <;> assumption)).elim

end Erdos837.Split
