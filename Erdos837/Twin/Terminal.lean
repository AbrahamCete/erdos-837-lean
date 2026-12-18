import Erdos837.Split.Terminal
import Erdos837.Twin.Cycle
import Erdos837.Twin.Certificates.Terminal

/-!
# The ten-vertex terminal graph

Slot 3 is the distinguished singleton; slot 6 is filled by the tight
five-cycle. The coordinates here are zero-based, as everywhere in the code.
-/

noncomputable section
namespace Erdos837.Twin
open Certificate
open Split (Family profile Realizes)

def terminalCore (w : Fin 6 → ℝ) :=
  w 0*w 1*w 3 + w 1*w 2*w 4 + w 0*w 3*w 4 + w 2*w 3*w 4 +
    w 0*w 2*w 5 + w 1*w 2*w 5 + w 2*w 3*w 5 + w 0*w 4*w 5

theorem terminal_graph : IsGraph terminalCore := by
  apply (graph_triples (V := Fin 6)
    [{0,1,3},{1,2,4},{0,3,4},{2,3,4},{0,2,5},{1,2,5},{2,3,5},{0,4,5}]
      (by decide +kernel)).congr
  intro x
  simp [terminalCore]
  ring

def blocks (i : Fin 6) : Piece := if i=5 then cyclePiece else emptyPiece

def mark : Parts blocks := ⟨2, ()⟩

def seed := profile mark (substitute blocks terminalCore)

theorem seed_graph : Realizes seed :=
  ⟨_,inferInstance,mark,_,substitution_graph blocks terminal_graph,rfl⟩

theorem part_mark (w : Parts blocks → ℝ) : partMass blocks w 2 = w mark := by
  change (∑ j : Unit, w ⟨2,j⟩) = w mark
  rw [Fintype.sum_unique]
  rfl

theorem terminal_formula (x : Fin 6 → ℝ) :
    decorated terminalCore (fun i ↦ (blocks i).value) x = terminalCore x + x 5^3/25 := by
  rw [decorated,Fin.sum_univ_six]
  simp [blocks,emptyPiece,cyclePiece]
  ring

def seedPoint : Fin 6 → ℝ := ![0.170524,0.038586,0.245837,0.165866,0.127280,0.251907]

theorem seed_terminal : Terminal seed where
  bound := by
    rintro d p ⟨w,hw,rfl,rfl⟩
    let x := partMass blocks w
    have hx : x ∈ weights (Fin 6) := partMass_weights blocks hw
    have he := hx.2
    rw [Fin.sum_univ_six] at he
    have hu : substitute blocks terminalCore w ≤
        decorated terminalCore (fun i ↦ (blocks i).value) x := substitute_upper blocks _ hw
    rw [terminal_formula,terminalCore] at hu
    rw [← part_mark w]
    change Bound (x 2) _
    refine ⟨hx.1 _,weight_le_one hx _,?_,?_,?_⟩
    · rcases le_total (x 0) 0.15 with h|h
      · exact hu.trans (by simpa using (terminal_low (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) he h))
      · exact hu.trans (by simpa using (terminal_high (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) he h))
    · intro hd
      exact hu.trans (by simpa using (terminal_mark (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) he hd))
    · exact (add_le_add_left hu _).trans (by simpa using (terminal_end (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) (hx.1 _) he))
  trial := by
    have hs : seedPoint ∈ weights (Fin 6) :=
      ⟨by intro i; fin_cases i <;> norm_num [seedPoint], by norm_num [Fin.sum_univ_six,seedPoint]⟩
    obtain ⟨w,hw,hm,he⟩ := substitute_attain blocks terminalCore hs
    refine ⟨_,⟨w,hw,?_,he⟩,?_⟩
    · rw [← part_mark w,hm]; rfl
    · norm_num [terminal_formula,terminalCore,seedPoint]

end Erdos837.Twin
