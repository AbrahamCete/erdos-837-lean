import Erdos837.Split.Certificates.Cases0
import Erdos837.Split.Certificates.ArmA

/-! Combining the support cases with the quadratic certificates. -/

namespace Erdos837.Split
open Certificate
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem armA_bound {z : Vec 8} (hz : z ∈ weights (Fin 8)) :
    armA z ≤ 0.2224992/6 := by
  obtain ⟨w,hm,hw⟩ := peak_exists armA_continuous (g := fun _ ↦ 0)
    continuous_const hz (by norm_num)
  apply hw.trans
  have hs := hm.wt.2
  rw [Fin.sum_univ_eight] at hs
  rcases armA_cases hm with
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨_,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,_,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,_,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,_,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,_,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,_,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,_⟩ |
    ⟨_,_,h2,h3,_,h5,h6,h7⟩ |
    ⟨_,h1,_,_,h4,h5,h6,h7⟩ |
    ⟨_,h1,_,h3,_,h5,h6,h7⟩ |
    ⟨_,h1,h2,_,h4,_,h6,h7⟩ |
    ⟨_,h1,h2,h3,h4,_,h6,_⟩ |
    ⟨_,h1,h2,h3,h4,h5,_,_⟩ |
    ⟨h0,_,_,h3,h4,h5,h6,_⟩ |
    ⟨h0,_,h2,_,_,h5,h6,h7⟩ |
    ⟨h0,_,h2,_,h4,_,h6,h7⟩ |
    ⟨h0,_,h2,h3,h4,_,_,h7⟩ |
    ⟨h0,_,h2,h3,h4,h5,_,_⟩ |
    ⟨h0,h1,_,_,h4,h5,_,h7⟩ |
    ⟨h0,h1,_,h3,_,h5,h6,_⟩ |
    ⟨h0,h1,_,h3,h4,_,_,h7⟩ |
    ⟨h0,h1,h2,_,_,h5,h6,_⟩ |
    ⟨h0,h1,h2,_,h4,h5,_,_⟩ |
    ⟨h0,h1,h2,h3,_,_,_,h7⟩ |
    ⟨h0,h1,h2,h3,_,_,h6,_⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨_,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  · unfold armA
    rw [h0,h1,h2,h3,h4,h5,h6,h7]
    norm_num
  · unfold armA
    rw [h1,h2,h3,h4,h5,h6,h7]
    norm_num
  · unfold armA
    rw [h0,h2,h3,h4,h5,h6,h7]
    norm_num
  · unfold armA
    rw [h0,h1,h3,h4,h5,h6,h7]
    norm_num
  · unfold armA
    rw [h0,h1,h2,h4,h5,h6,h7]
    norm_num
  · unfold armA
    rw [h0,h1,h2,h3,h5,h6,h7]
    norm_num
  · unfold armA
    rw [h0,h1,h2,h3,h4,h6,h7]
    norm_num
  · unfold armA
    rw [h0,h1,h2,h3,h4,h5,h7]
    norm_num
  · unfold armA
    rw [h0,h1,h2,h3,h4,h5,h6]
    norm_num
  · unfold armA
    rw [h2,h3,h5,h6,h7]
    rw [h2,h3,h5,h6,h7] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 1) (z := w 4) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h1,h4,h5,h6,h7]
    rw [h1,h4,h5,h6,h7] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 2) (z := w 3) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h1,h3,h5,h6,h7]
    rw [h1,h3,h5,h6,h7] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 2) (z := w 4) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h1,h2,h4,h6,h7]
    rw [h1,h2,h4,h6,h7] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 3) (z := w 5) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h1,h2,h3,h4,h6]
    rw [h1,h2,h3,h4,h6] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 5) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h1,h2,h3,h4,h5]
    rw [h1,h2,h3,h4,h5] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 6) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h3,h4,h5,h6]
    rw [h0,h3,h4,h5,h6] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 2) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h2,h5,h6,h7]
    rw [h0,h2,h5,h6,h7] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 3) (z := w 4) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h2,h4,h6,h7]
    rw [h0,h2,h4,h6,h7] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 3) (z := w 5) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h2,h3,h4,h7]
    rw [h0,h2,h3,h4,h7] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 5) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h2,h3,h4,h5]
    rw [h0,h2,h3,h4,h5] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 6) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h4,h5,h7]
    rw [h0,h1,h4,h5,h7] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 3) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h3,h5,h6]
    rw [h0,h1,h3,h5,h6] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 4) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h3,h4,h7]
    rw [h0,h1,h3,h4,h7] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 5) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h2,h5,h6]
    rw [h0,h1,h2,h5,h6] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 4) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h2,h4,h5]
    rw [h0,h1,h2,h4,h5] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 6) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h2,h3,h7]
    rw [h0,h1,h2,h3,h7] at hs
    have he := single_edge (hm.wt.1 4) (hm.wt.1 5) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armA
    rw [h0,h1,h2,h3,h6]
    rw [h0,h1,h2,h3,h6] at hs
    have he := single_edge (hm.wt.1 4) (hm.wt.1 5) (z := w 7) (by linarith only [hs])
    norm_num
    linarith only [he]
  · exact armA_on_125678 hm h0 h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_135678 hm h0 h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_245678 hm h0 h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_1235678 hm h0 h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_1245678 hm h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_1345678 hm h0 h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_2345678 hm h0 h1 h2 h3 h4 h5 h6 h7
  · exact armA_on_12345678 hm h0 h1 h2 h3 h4 h5 h6 h7

end Erdos837.Split
