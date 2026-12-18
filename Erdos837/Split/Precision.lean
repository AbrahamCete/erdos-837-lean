import Erdos837.Split.Certificates.Path0
import Erdos837.Split.Certificates.Path1
import Erdos837.Split.Certificates.Path2
import Erdos837.Split.Certificates.Path3

/-! # Certified bounds at the selector's transfer argument -/

noncomputable section
namespace Erdos837.Split
open Certificate

private def radius (n : ℕ) : ℝ := 1/10^30 + 1/10 * (1/20)^n

private theorem next_link {G : Family} {j k : Jet} {x v c : ℝ} {n : ℕ}
    (h : Link j k x v c) (hg : Good G) (hp : Approx G k (radius n)) :
    Approx (Stage G) j (radius (n+1)) := by
  apply h.propagate hg hp (by unfold radius; positivity)
  unfold radius ρ
  rw [pow_succ _ n]
  linarith

/-- Twenty-three successive links suffice regardless of the starting depth. -/
theorem sharp_profile {G : Family} (h : Terminal G) (m : ℕ) :
    Approx (chain G (m+23)) j00 (1/10^29) := by
  have a23 : Approx (chain G m) j23 (radius 0) :=
    (initial_approx (chain_good h m) (t := j23.t) (by norm_num [Zone,j23,lo,hi])).weaken
      (by norm_num [radius])
  have a22 := next_link link22 (chain_good h (m+0)) a23
  have a21 := next_link link21 (chain_good h (m+1)) a22
  have a20 := next_link link20 (chain_good h (m+2)) a21
  have a19 := next_link link19 (chain_good h (m+3)) a20
  have a18 := next_link link18 (chain_good h (m+4)) a19
  have a17 := next_link link17 (chain_good h (m+5)) a18
  have a16 := next_link link16 (chain_good h (m+6)) a17
  have a15 := next_link link15 (chain_good h (m+7)) a16
  have a14 := next_link link14 (chain_good h (m+8)) a15
  have a13 := next_link link13 (chain_good h (m+9)) a14
  have a12 := next_link link12 (chain_good h (m+10)) a13
  have a11 := next_link link11 (chain_good h (m+11)) a12
  have a10 := next_link link10 (chain_good h (m+12)) a11
  have a09 := next_link link09 (chain_good h (m+13)) a10
  have a08 := next_link link08 (chain_good h (m+14)) a09
  have a07 := next_link link07 (chain_good h (m+15)) a08
  have a06 := next_link link06 (chain_good h (m+16)) a07
  have a05 := next_link link05 (chain_good h (m+17)) a06
  have a04 := next_link link04 (chain_good h (m+18)) a05
  have a03 := next_link link03 (chain_good h (m+19)) a04
  have a02 := next_link link02 (chain_good h (m+20)) a03
  have a01 := next_link link01 (chain_good h (m+21)) a02
  have a00 := next_link link00 (chain_good h (m+22)) a01
  exact a00.weaken (by norm_num [radius])

end Erdos837.Split
