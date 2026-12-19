module

public import VCSimpler.FO.UnsignedSystems

/-! # Recovering the terminal row on a block of maximum grade -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System

open Finset
open scoped Classical ENat

variable {X : Type} [DecidableEq X] {s : System X} {S : Set X} {i j : s.Block}

/-- Equal trace grades force the larger row to restrict exactly. -/
theorem trace_entry_eq (le : i ≤ j) (tie : (s.round S).H i = (s.round S).H j)
    {x : X} (hx : x ∈ trace S i.val) :
    s.entry (trace S j.val) x = s.entry (trace S i.val) x := by
  have e := trace_nested S (show i.val ⊆ j.val from le)
  change s.data.grade (trace S i.val) = s.data.grade (trace S j.val) at tie
  rw [← e] at hx tie ⊢
  have hc := j.property
  have ha := i.property
  have sub : i.val ⊆ j.val := le
  have tb : trace S j.val ⊆ j.val := filter_subset _ _
  generalize trace S j.val = B at hx tie tb ⊢
  obtain ⟨f,hf⟩ := exists_enum j.val
  rw [← hf] at hc sub tb
  obtain ⟨U,_,hu⟩ := subset_map_iff.mp sub
  obtain ⟨V,_,hv⟩ := subset_map_iff.mp tb
  rw [hu] at ha
  rw [hu,hv,← map_inter] at hx tie ⊢
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  have h := (s.admitted f hc).laws.agree V U ha tie y hy
  exact congrArg Nat.cast h

/-- Every point of an attaining trace already has its limiting entry on
that block. No assumption about countability or termination is needed. -/
theorem b_eq_of_attaining (i : s.Block) (att : (↑((s.round S).H i) : ℕ∞) = s.K S)
    {x : X} (hx : x ∈ trace S i.val) :
    s.b S x = s.entry (trace S i.val) x := by
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup
    (fun k => (s.round S).entry ((s.round S).points k) x) i)
  obtain ⟨k,ik,jk⟩ := exists_ge_ge i j
  have tie := le_antisymm ((s.round S).mono ik) (ENat.natCast_le_natCast.mp
    ((le_iSup (fun u => ((s.round S).H u : ℕ∞)) k).trans_eq att.symm))
  exact ((s.round S).row_mono jk x).trans_eq (trace_entry_eq ik tie hx)

/-- Any attaining block detects whether some current entry is low. -/
theorem low_iff_of_attaining (i : s.Block) (att : (↑((s.round S).H i) : ℕ∞) = s.K S) :
    (∃ x ∈ S, s.b S x < s.K S) ↔
      ∃ x ∈ trace S i.val, s.entry (trace S i.val) x < s.K S := by
  constructor
  · rintro ⟨x,hx,lt⟩
    obtain ⟨j,p⟩ := s.covered hx
    have bound (k : s.Block) := ENat.natCast_le_natCast.mp
      ((le_iSup (fun u => ((s.round S).H u : ℕ∞)) k).trans_eq att.symm)
    obtain ⟨y,mem,low⟩ := (s.round S).bit bound p (lt.trans_eq att.symm)
    exact ⟨y,mem,(b_eq_of_attaining i att mem).symm.trans_lt (low.trans_eq att)⟩
  · rintro ⟨y,hy,lt⟩
    exact ⟨y,(mem_trace.mp hy).2,(b_eq_of_attaining i att hy).trans_lt lt⟩

end VCSimpler.FO.Unsigned.System
