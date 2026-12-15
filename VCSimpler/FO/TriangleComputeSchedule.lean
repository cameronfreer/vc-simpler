module

public import VCSimpler.FO.TriangleComputeData

/-! # A primitive recursive schedule for the two tips of each new triangle -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

open Encodable Primrec

/-- The final pairing coordinate is free, so requests occur arbitrarily late. -/
def owner (n : ℕ) : ℕ := n.unpair.1.unpair.1

theorem prim_owner : Primrec owner :=
  fst.comp (unpair.comp (fst.comp unpair))

/-- Use lists for computation. Neither repetitions nor their order affect the row. -/
def requests (n : ℕ) : List Dot × List Dot :=
  (@Encodable.decode (List Dot × List Dot) _ n.unpair.1.unpair.2).getD ([],[])

theorem prim_requests : Primrec requests :=
  option_getD.comp (Primrec.decode.comp (snd.comp (unpair.comp (fst.comp unpair))))
    (const ([],[]))

def row (n : ℕ) : Row := ((requests n).1.toFinset,(requests n).2.toFinset)

theorem book (x : ℕ) (s : Row) (m : ℕ) :
    ∃ n, m ≤ n ∧ owner n = x ∧ row n = s := by
  refine ⟨Nat.pair (Nat.pair x (encode (s.1.toList,s.2.toList))) m,
    Nat.right_le_pair _ _,by simp [owner],?_⟩
  simp [row,requests]

theorem rich : Rich owner := by
  intro x m
  obtain ⟨n,late,eq,_⟩ := book x (∅,∅) m
  exact ⟨n,late,eq⟩

/-- Attach one of the two tips to the earlier tips in its list. -/
def links (n : ℕ) (b : Bool) (l : List Dot) : Edges :=
  (l.filter fun a => a.1 < n).map fun a => ((n,b),a)

private theorem prim_links (b : Bool) {l : ℕ → List Dot} (hl : Primrec l) :
    Primrec fun n => links n b (l n) := by
  have early : PrimrecRel fun (a : Dot) (n : ℕ) => a.1 < n :=
    nat_lt.comp (fst.comp fst) snd
  exact list_map (early.listFilter.comp hl Primrec.id)
    (to₂ ((fst.pair (const b)).pair snd))

/-- Keep the old initial segment and append the two requested lists.
On short inputs the initial filter leaves the entire input unchanged. -/
def propose (n : ℕ) (E : Edges) : Edges :=
  (E.filter fun e => e.1.1 < n ∧ e.2.1 < n) ++
    links n false (requests n).1 ++ links n true (requests n).2

theorem prim_propose : Primrec₂ propose := by
  have old : PrimrecRel fun (e : Dot × Dot) (n : ℕ) => e.1.1 < n ∧ e.2.1 < n :=
    (nat_lt.comp (fst.comp (fst.comp fst)) snd).and
      (nat_lt.comp (fst.comp (snd.comp fst)) snd)
  exact to₂ (list_append.comp (list_append.comp (old.listFilter.comp snd fst)
    ((prim_links false (fst.comp prim_requests)).comp fst))
    ((prim_links true (snd.comp prim_requests)).comp fst))

theorem propose_of_short {n : ℕ} {E : Edges} (h : Short n E) :
    propose n E = E ++ links n false (requests n).1 ++ links n true (requests n).2 := by
  unfold propose
  rw [List.filter_eq_self.mpr (fun e he => decide_eq_true (h e he))]

theorem mem_propose (n : ℕ) (E : Edges) (a b : Dot) :
    (a,b) ∈ propose n E ↔
      ((a,b) ∈ E ∧ a.1 < n ∧ b.1 < n) ∨
      (a = (n,false) ∧ b ∈ (row n).1 ∧ b.1 < n) ∨
      (a = (n,true) ∧ b ∈ (row n).2 ∧ b.1 < n) := by
  simp [propose,links,row]
  exact or_congr Iff.rfl (or_congr (and_comm.trans (and_congr eq_comm Iff.rfl))
    (and_comm.trans (and_congr eq_comm Iff.rfl)))

theorem short_propose (n : ℕ) (E : Edges) : Short (n+1) (propose n E) := by
  rintro ⟨a,b⟩ he
  rcases (mem_propose n E a b).mp he with ⟨_,ha,hb⟩ | ⟨rfl,_,hb⟩ | ⟨rfl,_,hb⟩
  · exact ⟨Nat.lt_succ_of_lt ha,Nat.lt_succ_of_lt hb⟩
  · exact ⟨Nat.lt_succ_self _,Nat.lt_succ_of_lt hb⟩
  · exact ⟨Nat.lt_succ_self _,Nat.lt_succ_of_lt hb⟩

theorem agree_propose (n : ℕ) (E : Edges) :
    Agree (tips (propose n E)) (tips E) n := by
  rintro ⟨i,s⟩ ⟨j,t⟩ (hi : i < n) (hj : j < n)
  simp [tips,mem_propose,hi,hj,hi.ne,hj.ne]

theorem lists_propose (n : ℕ) (E : Edges) :
    Lists (tips (propose n E)) n (row n) := by
  rintro ⟨i,s⟩ (hi : i < n)
  simp [tips,mem_propose,mate,hi,hi.ne,hi.ne']

end VCSimpler.FO.TriangleGraph.Frame.Effective
