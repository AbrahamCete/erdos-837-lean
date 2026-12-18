import Erdos837.Split.Certificates.Cases1
import Erdos837.Split.Certificates.ArmB

/-! Combining the support cases with the quadratic certificates. -/

namespace Erdos837.Split
open Certificate
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem armB_bound {z : Vec 7} (hz : z ∈ weights (Fin 7)) :
    armB z ≤ 0.2403251/6 := by
  obtain ⟨w,hm,hw⟩ := peak_exists armB_continuous (g := fun _ ↦ 0)
    continuous_const hz (by norm_num)
  apply hw.trans
  have hs := hm.wt.2
  rw [Fin.sum_univ_seven] at hs
  rcases armB_cases hm with
    ⟨h0,h1,h2,h3,h4,h5,h6⟩ |
    ⟨_,h1,h2,h3,h4,h5,h6⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6⟩ |
    ⟨h0,h1,_,h3,h4,h5,h6⟩ |
    ⟨h0,h1,h2,_,h4,h5,h6⟩ |
    ⟨h0,h1,h2,h3,_,h5,h6⟩ |
    ⟨h0,h1,h2,h3,h4,_,h6⟩ |
    ⟨h0,h1,h2,h3,h4,h5,_⟩ |
    ⟨_,_,h2,_,h4,h5,h6⟩ |
    ⟨_,h1,_,h3,h4,_,h6⟩ |
    ⟨_,h1,h2,_,_,h5,h6⟩ |
    ⟨_,h1,h2,h3,_,h5,_⟩ |
    ⟨_,h1,h2,h3,h4,_,_⟩ |
    ⟨h0,_,_,_,h4,h5,h6⟩ |
    ⟨h0,_,_,h3,_,h5,h6⟩ |
    ⟨h0,_,h2,h3,_,_,h6⟩ |
    ⟨h0,_,h2,h3,h4,_,_⟩ |
    ⟨h0,h1,_,_,h4,h5,_⟩ |
    ⟨h0,h1,_,h3,_,h5,_⟩ |
    ⟨h0,h1,h2,_,_,_,h6⟩ |
    ⟨h0,h1,h2,_,h4,_,_⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6⟩ |
    ⟨h0,_,h2,h3,h4,h5,h6⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6⟩ |
    ⟨h0,h1,h2,h3,h4,h5,h6⟩
  · unfold armB
    rw [h0,h1,h2,h3,h4,h5,h6]
    norm_num
  · unfold armB
    rw [h1,h2,h3,h4,h5,h6]
    norm_num
  · unfold armB
    rw [h0,h2,h3,h4,h5,h6]
    norm_num
  · unfold armB
    rw [h0,h1,h3,h4,h5,h6]
    norm_num
  · unfold armB
    rw [h0,h1,h2,h4,h5,h6]
    norm_num
  · unfold armB
    rw [h0,h1,h2,h3,h5,h6]
    norm_num
  · unfold armB
    rw [h0,h1,h2,h3,h4,h6]
    norm_num
  · unfold armB
    rw [h0,h1,h2,h3,h4,h5]
    norm_num
  · unfold armB
    rw [h2,h4,h5,h6]
    rw [h2,h4,h5,h6] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 1) (z := w 3) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h1,h3,h4,h6]
    rw [h1,h3,h4,h6] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 2) (z := w 5) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h1,h2,h5,h6]
    rw [h1,h2,h5,h6] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 3) (z := w 4) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h1,h2,h3,h5]
    rw [h1,h2,h3,h5] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 4) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h1,h2,h3,h4]
    rw [h1,h2,h3,h4] at hs
    have he := single_edge (hm.wt.1 0) (hm.wt.1 5) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h4,h5,h6]
    rw [h0,h4,h5,h6] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 2) (z := w 3) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h3,h5,h6]
    rw [h0,h3,h5,h6] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 2) (z := w 4) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h2,h3,h6]
    rw [h0,h2,h3,h6] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 4) (z := w 5) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h2,h3,h4]
    rw [h0,h2,h3,h4] at hs
    have he := single_edge (hm.wt.1 1) (hm.wt.1 5) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h1,h4,h5]
    rw [h0,h1,h4,h5] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 3) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h1,h3,h5]
    rw [h0,h1,h3,h5] at hs
    have he := single_edge (hm.wt.1 2) (hm.wt.1 4) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h1,h2,h6]
    rw [h0,h1,h2,h6] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 4) (z := w 5) (by linarith only [hs])
    norm_num
    linarith only [he]
  · unfold armB
    rw [h0,h1,h2,h4]
    rw [h0,h1,h2,h4] at hs
    have he := single_edge (hm.wt.1 3) (hm.wt.1 5) (z := w 6) (by linarith only [hs])
    norm_num
    linarith only [he]
  · exact armB_on_12467 hm h0 h1 h2 h3 h4 h5 h6
  · exact armB_on_14567 hm h0 h1 h2 h3 h4 h5 h6
  · exact armB_on_123456 hm h0 h1 h2 h3 h4 h5 h6
  · exact armB_on_123467 hm h0 h2 h3 h4 h5 h6
  · exact armB_on_124567 hm h0 h1 h2 h3 h4 h5 h6
  · exact armB_on_134567 hm h0 h1 h2 h3 h4 h5 h6
  · exact armB_on_1234567 hm h0 h1 h2 h3 h4 h5 h6

end Erdos837.Split
