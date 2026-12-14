module

public import VCSimpler.FO.AuxiliaryLevelOne
public import VCSimpler.FO.AuxiliaryDecodeBlock

/-! # Stability of decoded blocks

The stable cardinality of the edge sets gives actual isomorphisms of
admissible blocks. The conclusions are independent of the enumerations
chosen when reading the finite tables.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {l : Laws M} {n : ℕ} [NeZero n] {z : M} {U V : Finset M}

namespace Stable

variable (q : Stable l n z U V)
  (D : DecodedBlock l.toLocalLaws n U) (E : DecodedBlock l.toLocalLaws (n+1) V)

/-- The image on the coordinates of any two decodings. -/
def blockMap (q : Stable l n z U V) (D : DecodedBlock l.toLocalLaws n U)
    (E : DecodedBlock l.toLocalLaws (n+1) V) : UnsignedCode.Embedding D.p E.p :=
  D.transport E q.e q.closed_iff q.rows

theorem blockMap_surjective : Function.Surjective (q.blockMap D E) :=
  D.transport_surjective E q.e q.closed_iff q.rows

theorem blockMap_moves (i : Fin D.k) :
    Moves n z (D.edge i) (E.edge (q.blockMap D E i)) := by
  apply (q.moves _ _).mpr
  exact (D.transport_apply E q.e q.closed_iff q.rows i).symm

end Stable

variable (l : Laws M)

/-- Every starting finite set admits a sequence of supports closed under
all defined images. Past some level, these have admissible decodings and
the path maps induce isomorphisms for any choice of the decodings. -/
theorem stable_blocks (cofinal : l.order.Cofinal) (start : ℕ) (z : ℕ → M)
    (base : ∀ x ∈ U, Vertex start x) :
    ∃ W : ℕ → Finset M, W 0 = U ∧
      (∀ i, Step (start+i+1) (z i) (W i) (W (i+1))) ∧
      ∃ k, ∀ i ≥ k,
        Nonempty (DecodedBlock l.toLocalLaws (start+i+1) (W i)) ∧
        ∀ (D : DecodedBlock l.toLocalLaws (start+i+1) (W i))
          (E : DecodedBlock l.toLocalLaws (start+i+2) (W (i+1))),
          ∃ f : UnsignedCode.Embedding D.p E.p, Function.Surjective f ∧
          ∀ j, Moves (start+i+1) (z i) (D.edge j) (E.edge (f j)) := by
  obtain ⟨W,eq,step,k,h⟩ := stable_tail l cofinal start z base
  refine ⟨W,eq,step,k,fun i hi => ?_⟩
  obtain ⟨q⟩ := h i hi
  exact ⟨DecodedBlock.exists_of_light l.toLocalLaws (n := start+i+1) (W i) q.vert q.light,
    fun D E => ⟨q.blockMap D E,q.blockMap_surjective D E,q.blockMap_moves D E⟩⟩

/-- Every finite family of surviving runs can be placed inside a single
stable tail. The supports are allowed to contain additional edges. -/
theorem cover_runs (cofinal : l.order.Cofinal) {p : ℕ → M} (F : Finset (Run p)) :
    ∃ W : ℕ → Finset M,
      (∀ i, Step (i+1) (p (i+1)) (W i) (W (i+1))) ∧
      (∀ r ∈ F, ∀ i, r.edge i ∈ edgesOn l.toLocalLaws (i+1) (W i)) ∧
      ∃ k, ∀ i ≥ k, Nonempty (Stable l (i+1) (p (i+1)) (W i) (W (i+1))) := by
  let U := F.biUnion fun r => r.edge 0
  have base : ∀ x ∈ U, Vertex 0 x := by
    intro x hx
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,eq⟩ := r.singleton l
    rw [eq,mem_singleton] at hr
    exact hr.symm ▸ hy
  obtain ⟨W,eq,step,k,h⟩ := stable_tail l cofinal 0 (fun i => p (i+1)) base
  simp only [Nat.zero_add] at step h
  refine ⟨W, step,?_,k,h⟩
  intro r hr i
  have sub : r.edge i ⊆ W i := by
    induction i with
    | zero => rw [eq]; exact subset_biUnion_of_mem (fun r => r.edge 0) hr
    | succ i ih => exact (step i).output ih (r.follows _ (Nat.zero_le _))
  obtain ⟨a,ha,e⟩ := (r.follows.tail (Nat.zero_le i)).listed l
  exact (mem_edgesOn l.toLocalLaws).mpr ⟨sub, a,ha.1,e⟩

end VCSimpler.FO.Auxiliary.Survival
