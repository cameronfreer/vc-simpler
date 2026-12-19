module

public import VCSimpler.Segments
public import VCSimpler.RankInvariance

/-! # Fibres of the length-ω₁ truncation of Scott processes

All processes of rank at least ω₁ have the same segment. This segment has
ℵ₂ extensions, and every other segment determines a single full process.
-/

@[expose] public section

namespace VCSimpler.Scott

open Ordinal Cardinal Reading
open scoped Classical

universe u

/-- Process rank on potential-isomorphism classes. -/
noncomputable def AllProcesses.rank : AllProcesses.{u} → Ordinal.{u} :=
  Quotient.lift (fun x => processRank x.val.carrier)
    (fun _ _ h => (ranks_of_potential h).1)

@[simp] theorem AllProcesses.rank_mk (M : Model.{u}) :
    AllProcesses.rank ⟦⟨M,trivial⟩⟧ = processRank M.carrier := rfl

/-- Retain the levels at every depth strictly below ω₁. -/
noncomputable def truncate : AllProcesses.{u} → Segments.{u} :=
  Quotient.map Subtype.val fun x y h =>
    (initial_iff (isSuccLimit_omega 1) x.val y.val).mpr (.inl h)

@[simp] theorem truncate_mk (M : Model.{u}) :
    truncate ⟦⟨M,trivial⟩⟧ = ⟦M⟧ := rfl

theorem truncate_surjective : Function.Surjective truncate.{u} := by
  intro p
  induction p using Quotient.inductionOn with
  | _ M => exact ⟨⟦⟨M,trivial⟩⟧,rfl⟩

/-- Truncation identifies distinct processes exactly when both ranks reach ω₁. -/
theorem truncate_eq_iff (p q : AllProcesses.{u}) :
    truncate p = truncate q ↔ p = q ∨
      Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ p.rank ∧
      Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ q.rank := by
  refine Quotient.inductionOn₂ p q ?_
  rintro ⟨M,_⟩ ⟨N,_⟩
  rw [truncate_mk,truncate_mk,Quotient.eq,initial_iff (isSuccLimit_omega 1),Quotient.eq,
    AllProcesses.rank_mk,AllProcesses.rank_mk,process_ge_iff M.base,process_ge_iff N.base]
  rfl

theorem truncate_eq_of_high {p q : AllProcesses.{u}}
    (hp : Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ p.rank)
    (hq : Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ q.rank) :
    truncate p = truncate q :=
  (truncate_eq_iff p q).mpr (.inr ⟨hp,hq⟩)

/-- Segments realized by processes of uncountable rank. -/
def highSegments : Set Segments.{u} :=
  {p | ∃ q : AllProcesses.{u}, Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ q.rank ∧ truncate q = p}

theorem truncate_mem_highSegments_iff (q : AllProcesses.{u}) :
    truncate q ∈ highSegments ↔ Ordinal.lift.{u} (ω₁ : Ordinal.{0}) ≤ q.rank := by
  refine ⟨?_,fun h => ⟨q,h,rfl⟩⟩
  rintro ⟨p,h,eq⟩
  rcases (truncate_eq_iff p q).mp eq with rfl | both
  · exact h
  · exact both.2

theorem high_segments_count : #highSegments.{u} = 1 := by
  obtain ⟨s⟩ := examples.{u} 0
  let q : AllProcesses.{u} := ⟦⟨s.X,trivial⟩⟧
  have : Nonempty highSegments.{u} := ⟨truncate q,q,s.rank.ge,rfl⟩
  have : Subsingleton highSegments.{u} := by
    constructor
    rintro ⟨_,p,hp,rfl⟩ ⟨_,q,hq,rfl⟩
    exact Subtype.ext (truncate_eq_of_high hp hq)
  exact mk_eq_one _

/-- Number of full processes extending an arbitrary length-ω₁ segment. -/
theorem segment_fibre_count (p : Segments.{u}) :
    #{q : AllProcesses.{u} // truncate q = p} = if p ∈ highSegments then ℵ_ 2 else 1 := by
  split
  · rename_i high
    obtain ⟨q,hq,rfl⟩ := high
    apply count_including_generics
    intro w hw s
    apply truncate_eq_of_high _ hq
    exact (process_ge_iff s.X.base).mpr ⟨_,receiver_project s.recv hw⟩
  · rename_i low
    obtain ⟨q,rfl⟩ := truncate_surjective p
    have eq : {r | truncate r = truncate q} = {q} := by
      ext r
      rw [Set.mem_ofPred_eq,Set.mem_singleton_iff,truncate_eq_iff]
      exact or_iff_left (fun h => low ((truncate_mem_highSegments_iff q).mpr h.2))
    change #({r | truncate r = truncate q} : Set AllProcesses) = 1
    rw [eq,mk_singleton]

/-- The fibre size can be read from any model presenting the segment. -/
theorem fibre_count (M : Model.{u}) :
    #{q : AllProcesses.{u} // truncate q = (⟦M⟧ : Segments.{u})} =
      if Reaches M.carrier ω₁ then ℵ_ 2 else 1 := by
  have h := segment_fibre_count (truncate ⟦⟨M,trivial⟩⟧)
  rw [truncate_mem_highSegments_iff,AllProcesses.rank_mk,process_ge_iff M.base] at h
  exact h

end VCSimpler.Scott
