module

public import VCSimpler.FO.LabelReadSuitable

/-! # A single move puts a prescribed finite family into the generated end -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival
open scoped Classical

variable {M : Type} [lang.Structure M] [DecidableEq M]
    {A : Laws M} {p : ℕ → M} [DecidableEq (Point A p)] {i n : ℕ}
    {a : Fin n → M} {F : Finset (Run p)}

omit [lang.Structure M] [DecidableEq M] in
theorem range_snoc (a : Fin n → M) (x : M) : Set.range a ⊆ Set.range (Fin.snoc a x) := by
  rintro _ ⟨k,rfl⟩
  exact ⟨k.castSucc,Fin.snoc_castSucc ..⟩

/-- The choice of node is independent of the level at which we close the
enlarged tuple, and independent of how its stable end is enumerated. -/
theorem Suitable.one_node (s : Suitable A p i a F) (hp : MarkedPath p) (ne : F.Nonempty)
    (D : Finset (Point A p)) :
    ∃ z, Node (i + D.card) z ∧ ∀ {j} {H : Finset (Run p)},
      Suitable A p j (Fin.snoc a z) H → D ⊆ H.image (point A) := by
  obtain ⟨r,hr⟩ := ne
  obtain ⟨z,hz,_,hit⟩ := node_for_survivors A hp i (run_mem_edges A r i (Finset.Subset.refl _)) D
  refine ⟨z,hz,?_⟩
  intro j H t x hx
  let k := max (i+D.card) j
  have le : i+D.card ≤ k := le_max_left _ _
  have high := t.later (le_max_right (i+D.card) j)
  have named : z ∉ Exceptional.unused M := fun h => h (.nodes _) hz
  have mem : z ∈ generated p k (Fin.snoc a z) := by
    have h := coord_mem p k (Fin.snoc a z) (Fin.last n)
    simpa using h (by simpa using named)
  have sub := (s.contains hr).trans (generated_mono A hp (Nat.le_of_add_right_le le)
    (range_snoc a z))
  exact (high.mem_iff _).mpr (hit le (generated_closed A _ _ _) (last_mem _ _ _) mem sub x hx)

end VCSimpler.FO.Auxiliary.LabelRead
