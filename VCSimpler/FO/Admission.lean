module

public import VCSimpler.FO.Completion
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod

/-! # From local copy requests to completion and automatic reception -/

@[expose] public section

namespace VCSimpler.FO

/-- The requests can contain arbitrary information about the root and the
desired copy. Parts and their request lists persist across attachments. -/
structure Admission (S E R : Type*) [Preorder S] where
  parts : S → Finset E
  size : E → ℕ
  cost : R → ℕ
  needs : E → Finset R
  bounded {e r} : r ∈ needs e → cost r < size e
  occurs : S → R → Prop
  persistent {s t r} : s ≤ t → occurs s r → occurs t r
  serve (s : S) (e : E) (r : R) : e ∈ parts s → r ∈ needs e → ¬ occurs s r →
    ∃ t, s ≤ t ∧ occurs t r ∧ ∀ v ∈ parts t, v ∈ parts s ∨ size v ≤ cost r

namespace Admission

variable {S E R : Type*} [Preorder S] (a : Admission S E R)

open Classical in
noncomputable def missing (s : S) : Finset (E × R) :=
  (a.parts s).biUnion fun e => ({e} : Finset E) ×ˢ ((a.needs e).filter fun r => ¬ a.occurs s r)

theorem missing_iff {s e r} :
    (e,r) ∈ a.missing s ↔ e ∈ a.parts s ∧ r ∈ a.needs e ∧ ¬ a.occurs s r := by
  classical
  simp [missing]

/-- Implement a descending sweep by actual single-copy attachments. Each
new part belongs to a requested copy and hence has lower trigger size. -/
noncomputable def requests : Requests S (E × R) where
  pending := a.missing
  size p := a.size p.1
  attach := by
    rintro s ⟨e,r⟩ h
    obtain ⟨he,hr,absent⟩ := a.missing_iff.mp h
    obtain ⟨t,ext,hit,old⟩ := a.serve s e r he hr absent
    refine ⟨t,ext,?_⟩
    rintro ⟨u,v⟩ live le
    obtain ⟨hu,hv,no⟩ := a.missing_iff.mp live
    have prior := (old u hu).resolve_right (not_le_of_gt ((a.bounded hr).trans_le le))
    exact ⟨a.missing_iff.mpr ⟨prior,hv,fun h => no (a.persistent ext h)⟩,
      fun h => no ((show v = r from congrArg Prod.snd h).symm ▸ hit)⟩

theorem finish (s : S) :
    ∃ t, s ≤ t ∧ ∀ e ∈ a.parts t, ∀ r ∈ a.needs e, a.occurs t r := by
  obtain ⟨t,le,empty⟩ := a.requests.complete s
  refine ⟨t,le,?_⟩
  intro e he r hr
  by_contra fail
  have h : (e,r) ∈ a.requests.pending t := a.missing_iff.mpr ⟨he,hr,fail⟩
  rw [empty] at h
  exact Finset.notMem_empty _ h

end Admission

/-- In an infinite system any fixed finite root is contained in a trigger
of adequate size strictly inside another block. For the transfer, enlarge
the root by representatives of the desired quotient labels first. -/
theorem automatic {X : Type*} [DecidableEq X] [Infinite X]
    (block : Finset X → Prop) (cover : ∀ s, ∃ b, block b ∧ s ⊆ b)
    (root : Finset X) (cost : ℕ) (occurs : Finset X → Prop)
    (test : ∀ E F, block E → block F → root ⊆ E → E ⊂ F → cost < E.card → occurs F) :
    ∃ F, block F ∧ occurs F := by
  obtain ⟨s,hs⟩ := Finset.exists_card_eq (α := X) (cost+1)
  obtain ⟨E,e,sub⟩ := cover (root ∪ s)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset E
  obtain ⟨F,f,hf⟩ := cover (insert x E)
  have strict : E ⊂ F :=
    ⟨(Finset.subset_insert ..).trans hf,fun h => hx (h (hf (Finset.mem_insert_self ..)))⟩
  have enough := Finset.card_le_card (Finset.subset_union_right.trans sub)
  exact ⟨F,f,test E F e f (Finset.subset_union_left.trans sub) strict (by omega)⟩

end VCSimpler.FO
