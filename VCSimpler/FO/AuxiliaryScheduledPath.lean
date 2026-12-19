module

public import VCSimpler.FO.AuxiliaryScheduledBlocks
public import VCSimpler.FO.AuxiliaryPathStepBlock

/-! # Scheduled unions in the coordinates of the path construction

The child step specifies an edge for each point, on the whole vertex
union of the block. These are already the coordinates of a decoding.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M X : Type} [lang.Structure M] [DecidableEq M] [DecidableEq X]
  {l : Laws M} {p : ℕ → M} {s : Unsigned.System X}

namespace Scheduled

section Decode

variable {k n : ℕ} [NeZero n] {q : Data (Fin k)} (D : PathStep.Block l n q)

theorem mem_block {A : Finset M} :
    A ∈ edgesOn l.toLocalLaws n (univ.biUnion D.edge) ↔ ∃ i, D.edge i = A := by
  rw [mem_edgesOn]
  constructor
  · rintro ⟨sub,a,ha,rfl⟩
    obtain ⟨i,hi⟩ := (D.complete a sub).mp ha
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,ha⟩ := D.listing i
    exact ⟨subset_biUnion_of_mem _ (mem_univ i),a,D.edgeAt ha,ha⟩

noncomputable def blockEquiv :
    Fin k ≃ ↥(edgesOn l.toLocalLaws n (univ.biUnion D.edge)) := by
  let f : Fin k → ↥(edgesOn l.toLocalLaws n (univ.biUnion D.edge)) :=
    fun i => ⟨D.edge i,(mem_block D).mpr ⟨i,rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun i j e => D.valid.inj (congrArg Subtype.val e),?_⟩
  rintro ⟨A,hA⟩
  obtain ⟨i,eq⟩ := (mem_block D).mp hA
  exact ⟨i,Subtype.ext eq⟩

/-- Decode the child-step block using its given numbering. -/
noncomputable def decoding : DecodedBlock l.toLocalLaws n (univ.biUnion D.edge) where
  k := k
  bound := D.valid.bound
  p := q
  admissible := D.valid.admissible
  edge := blockEquiv D
  part := D.valid.part
  size := D.valid.size
  read := D.read

theorem decoding_actual (a : Fin k) : (decoding D).actual a = D.edge a := rfl

end Decode

variable {d : ℕ → ℕ}

/-- No reindexing is necessary when the child step uses the prescribed
enumerations directly. -/
noncomputable def ofBlocks (l : Laws M) (p : ℕ → M) (s : Unsigned.System X)
    (B : (i : ℕ) → Fin (d i) ↪ X)
    (F : ∀ i, PathStep.Block l (i+1) (Unsigned.enumerate s.data (B i)))
    (exhaust : ∀ x, ∃ i a, B i a = x)
    (step : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      Moves (i+1) (p (i+1)) ((F i).edge a) ((F (i+1)).edge b))
    (visit : ∀ r : Run p, ∃ i a, (F i).edge a = r.edge i) :
    Scheduled l p s where
  U i := univ.biUnion (F i).edge
  F i := decoding (F i)
  label := B
  read _ := rfl
  exhaust := exhaust
  step := step
  visit r := by
    obtain ⟨i,h⟩ := visit r
    exact ⟨i,(mem_block (F i)).mpr h⟩

/-- A scheduled edge may have died before this step. Otherwise, if its
current support has any defined output at this step, the current support
must already be among the selected edges. -/
noncomputable def ofPath (l : Laws M) (p : ℕ → M) (s : Unsigned.System X)
    (B : (i : ℕ) → Fin (d i) ↪ X)
    (F : ∀ i, PathStep.Block l (i+1) (Unsigned.enumerate s.data (B i)))
    (exhaust : ∀ x, ∃ i a, B i a = x)
    (step : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      Moves (i+1) (p (i+1)) ((F i).edge a) ((F (i+1)).edge b))
    (e : ℕ → M) (cover : ∀ x, {x} ∈ edgesOn l.toLocalLaws 1 {x} → ∃ i, e i = x)
    (check : ∀ i (a : ℕ → Finset M), a 0 = {e i} →
      (∀ j < i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
      ∀ y, Moves (i+1) (p (i+1)) (a i) y → ∃ b, (F i).edge b = a i) :
    Scheduled l p s := by
  refine ofBlocks l p s B F exhaust step ?_
  intro r
  obtain ⟨x,_,eq⟩ := r.singleton l
  obtain ⟨a,ha,ea⟩ := r.follows.listed l
  obtain ⟨i,rfl⟩ := cover x ((mem_edgesOn _).mpr ⟨Subset.rfl,a,ha.1,ea.trans eq⟩)
  exact ⟨i,check i r.edge eq (fun j _ => r.follows j (Nat.zero_le _)) _
    (r.follows i (Nat.zero_le _))⟩

end Scheduled
end VCSimpler.FO.Auxiliary.Survival
