module

public import VCSimpler.FO.NodeStep
public import VCSimpler.FO.AuxiliaryTail

/-! # Coding a finite sequence of edges by one node

Starting from an edge at level n, prescribe an edge at each of the next
k levels. The last node determines the preceding nodes by their parents.
Closure under their transfers then recovers the edges in forward order.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {n : ℕ} [NeZero n] {x z : M} {A B : Finset M}

/-- Closure under transfers recovers the entire output edge from the
selector and the vertices of the input edge, regardless of their listing. -/
theorem Moves.subset_of_closed (move : Moves n z A B) {h : ℕ} {D : Set M}
    (closed : ClosedThrough h D) (lt : n < h) (hz : z ∈ D) (sub : ↑A ⊆ D) :
    ↑B ⊆ D := by
  obtain ⟨a, y, tr, rfl, rfl⟩ := move
  rw [range_image] at sub ⊢
  exact closed.transfer n lt z hz a sub y tr.1

/-- One descendant of the starting node suffices for every closed carrier
through the last prescribed level. The starting node need not be in the
carrier in advance, and the auxiliary path need not be marked. -/
theorem node_trace (L : Laws M) (hx : Node (n-1) x) (a : A ∈ edgesOn L.toLocalLaws n A)
    (bs : List (Finset M))
    (edges : ∀ i : Fin bs.length, bs.get i ∈ edgesOn L.toLocalLaws (n + i.val + 1) (bs.get i)) :
    ∃ z, Node (n + bs.length - 1) z ∧ Ancestor (n-1) x (n + bs.length - 1) z ∧
      ∀ {h : ℕ} {D : Set M}, n + bs.length ≤ h → ClosedThrough h D →
        z ∈ D → ↑A ⊆ D → ∀ B ∈ bs, (B : Set M) ⊆ D := by
  induction bs generalizing n x A with
  | nil => exact ⟨x, hx, .refl hx, by simp⟩
  | cons B bs ih =>
    have b : B ∈ edgesOn L.toLocalLaws (n+1) B := edges ⟨0, by simp⟩
    obtain ⟨y, par, move⟩ := node_step L n hx a b
    have hn : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
    have ny : Node n y := hn ▸ (L.nodes.parent_typed _ _ _ par).1
    have xy : Ancestor (n-1) x n y := by
      simpa only [hn] using (Ancestor.refl hx).step par
    have tail (i : Fin bs.length) :
        bs.get i ∈ edgesOn L.toLocalLaws (n + 1 + i.val + 1) (bs.get i) := by
      rw [Nat.add_right_comm n 1 i.val]
      exact edges i.succ
    obtain ⟨z, nz, yz, recover⟩ := ih (n := n+1) ny b tail
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm n bs.length 1]
    refine ⟨z, nz, xy.trans yz, ?_⟩
    intro h D le closed hz sub
    have hy := closed.ancestor yz (by omega) hz
    have out := move.subset_of_closed closed (by omega) hy sub
    intro C hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact out
    · exact recover le closed hz out C hc

/-- The same coding for a family indexed by the successive offsets. -/
theorem node_trace_fin (L : Laws M) (hx : Node (n-1) x) (a : A ∈ edgesOn L.toLocalLaws n A)
    {k : ℕ} (B : Fin k → Finset M)
    (edges : ∀ i, B i ∈ edgesOn L.toLocalLaws (n + i.val + 1) (B i)) :
    ∃ z, Node (n + k - 1) z ∧ Ancestor (n-1) x (n + k - 1) z ∧
      ∀ {h : ℕ} {D : Set M}, n + k ≤ h → ClosedThrough h D →
        z ∈ D → ↑A ⊆ D → ∀ i, (B i : Set M) ⊆ D := by
  have valid (i : Fin (List.ofFn B).length) :
      (List.ofFn B).get i ∈ edgesOn L.toLocalLaws (n + i.val + 1) ((List.ofFn B).get i) := by
    rw [List.get_eq_getElem, List.getElem_ofFn]
    exact edges (i.cast List.length_ofFn)
  have trace := node_trace L hx a (List.ofFn B) valid
  rw [List.length_ofFn] at trace
  obtain ⟨z, nz, path, recover⟩ := trace
  exact ⟨z, nz, path, fun le closed hz sub i =>
    recover le closed hz sub (B i) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩

variable {p : ℕ → M}

private theorem Run.mem_self (L : Laws M) (r : Run p) (i : ℕ) :
    r.edge i ∈ edgesOn L.toLocalLaws (i+1) (r.edge i) := by
  obtain ⟨a,listed,eq⟩ := (r.follows.tail (Nat.zero_le i)).listed L
  exact (mem_edgesOn _).mpr ⟨Finset.Subset.refl _,a,listed.1,eq⟩

/-- A single extra node forces representatives of a prescribed finite set
of survivors into each sufficiently high closed diagram containing the
starting edge and the marked path. Indices for runs start at zero. -/
theorem node_for_survivors (L : Laws M) (path : MarkedPath p) (i : ℕ)
    (a : A ∈ edgesOn L.toLocalLaws (i+1) A) (F : Finset (Point L p)) :
    ∃ z, Node (i + F.card) z ∧ Ancestor i (p i) (i + F.card) z ∧
      ∀ {m : ℕ} {D : Set M}, i + F.card ≤ m → ClosedThrough (m+1) D →
        p m ∈ D → z ∈ D → ↑A ⊆ D →
        ∀ q ∈ F, ∃ r : Run p, point L r = q ∧ (r.edge m : Set M) ⊆ D := by
  let f := F.equivFin.symm
  let r (j : Fin F.card) : Run p := (f j).val.out
  let B (j : Fin F.card) := (r j).edge (i+1+j.val)
  have hx : Node (i+1-1) (p i) := L.marks.typed _ _ (path.marked i)
  obtain ⟨z,hz,hp,trace⟩ := node_trace_fin L hx a B (fun j => (r j).mem_self L _)
  rw [show i+1+F.card-1 = i+F.card by omega] at hz hp
  refine ⟨z,hz,hp,?_⟩
  intro m D le closed top inD sub q hq
  obtain ⟨j,eq⟩ := f.surjective ⟨q,hq⟩
  refine ⟨r j,(Quotient.out_eq (f j).val).trans (congrArg Subtype.val eq),?_⟩
  have first : ((r j).edge (i+1+j.val) : Set M) ⊆ D :=
    trace (by omega) closed inD sub j
  have step (k : ℕ) (lower : i+1+j.val ≤ k) (upper : k ≤ m) :
      ((r j).edge k : Set M) ⊆ D := by
    induction k, lower using Nat.le_induction with
    | base => exact first
    | succ k _ ih =>
      have mem := closed.ancestor (path.ancestor L.marks upper) (by omega) top
      exact ((r j).follows k (Nat.zero_le _)).subset_of_closed closed (by omega) mem
        (ih (by omega))
  exact step m (by omega) le_rfl

end VCSimpler.FO.Auxiliary.Survival
