import Erdos837.Subgraph
import Erdos837.Values

/-!
# The sequence form of the Frankl–Rödl local non-jump criterion

For fixed order there are only finitely many labelled graphs. This
converts right accumulation into actual sequences satisfying the local
hypothesis, without knowing an explicit bound on their orders.
-/

namespace Erdos837
open Finset Filter Topology Hypergraph

/-- All subgraphs on at most `m` vertices are tested, including ones
obtained by deleting edges. The witness at index zero is immaterial. -/
theorem frankl_rodl_nonjump {α : ℝ} (n : ℕ → ℕ)
    (G : (m : ℕ) → Finset (Finset (Fin (n m))))
    (h : ∀ m ≥ 1, (G m).IsUniform 3 ∧ α < lagrangian (G m) ∧ LocalBound (G m) m α) :
    ∀ β > α, ¬ Hypergraph.HasDensityJump 3 α β true := by
  apply local_nonjump
  intro m
  obtain ⟨hu,ha,hl⟩ := h (m+1) (by omega)
  exact ⟨_,_,hu,ha,fun U hU => (LocalBound.iff_induced hu _).mp hl U
    (hU.trans m.le_succ)⟩

/-- An empty open interval of values to the right of any threshold,
provided the order is bounded by `m`. Pad with isolated vertices to
reduce the finiteness argument to a single type. -/
theorem bounded_order_gap (α : ℝ) (m : ℕ) :
    ∃ β > α, ∀ k ≤ m, ∀ H : Finset (Finset (Fin k)),
      H.IsUniform 3 → lagrangian H < β → lagrangian H ≤ α := by
  have he : ∀ᶠ b in 𝓝 α, ∀ H : Finset (Finset (Fin m)),
      lagrangian H < b → lagrangian H ≤ α := by
    refine eventually_all.mpr fun H => ?_
    rcases le_or_gt (lagrangian H) α with h | h
    · exact Eventually.of_forall fun _ _ => h
    · exact (gt_mem_nhds h).mono fun _ hb hh => (hh.not_ge hb.le).elim
  have hgt : ∀ᶠ b in 𝓝[>] α, α < b := self_mem_nhdsWithin
  obtain ⟨β,hβ,hh⟩ := (hgt.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨β,hβ,fun k hk H hu => ?_⟩
  rw [← lagrangian_relabel hu (Fin.castLEEmb hk)]
  exact hh _

/-- Local witnesses exist for each order, not merely a sequence of
right approximants. `RightLimit` is in raw units, so the threshold is
multiplied by six. -/
theorem RightLimit.local_witnesses {a : ℝ} (h : RightLimit a) :
    ∃ (n : ℕ → ℕ) (G : (m : ℕ) → Finset (Finset (Fin (n m)))),
      ∀ m, (G m).IsUniform 3 ∧ 6*a < lagrangian (G m) ∧ LocalBound (G m) m (6*a) := by
  have hex (m : ℕ) : ∃ (n : ℕ) (G : Finset (Finset (Fin n))),
      G.IsUniform 3 ∧ 6*a < lagrangian G ∧ LocalBound G m (6*a) := by
    obtain ⟨β,hβ,hb⟩ := bounded_order_gap (6*a) m
    obtain ⟨y,⟨V,inst,inh,H,hu,he⟩,hl,hr⟩ := h (β/6) (by linarith)
    let f := (Fintype.equivFin V).toEmbedding
    have hg := (lagrangian_relabel hu f).trans he
    refine ⟨_,relabel H f,relabel_uniform hu f,by linarith,?_⟩
    intro k hk K hK g hsub
    have hs : relabel K g ⊆ relabel H f := by
      intro e he
      obtain ⟨u,hu,rfl⟩ := mem_relabel.mp he
      exact hsub u hu
    apply hb k hk K hK
    rw [← lagrangian_relabel hK g]
    exact (lagrangian_mono hs).trans_lt (by linarith)
  choose n G hG using hex
  exact ⟨n,G,hG⟩

end Erdos837
