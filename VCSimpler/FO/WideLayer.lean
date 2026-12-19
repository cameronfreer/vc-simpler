module

public import VCSimpler.FO.WideClique

/-! # Adding one layer of triangles

All requests in a layer refer to strictly earlier layers. We give no
links between distinct new pairs. Thus a linked finite set of triangles
sees at most one new row, for which we already have a valid witness.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

variable {I X : Type} {o : I → X} {P : Tests (Vertex X I)}
  {R : SimpleGraph (Dot I)} {level : I → ℕ} {r : I → Row I} {n : ℕ}

def Allowed (o : I → X) (P : Tests (Vertex X I)) (level : I → ℕ)
    (R : SimpleGraph (Dot I)) (i : I) (t : Row I) : Prop :=
  ∃ S, Valid o P S ∧ AgreeOn S R {j | level j < level i} ∧ Lists level S i t

def newEdge (o : I → X) (P : Tests (Vertex X I)) (level : I → ℕ)
    (R : SimpleGraph (Dot I)) (r : I → Row I) (n : ℕ) (a b : Dot I) : Prop :=
  level a.1 = n+1 ∧ level b.1 ≤ n ∧ Allowed o P level R a.1 (r a.1) ∧
    b ∈ (if a.2 then (r a.1).2 else (r a.1).1)

def layer (o : I → X) (P : Tests (Vertex X I)) (level : I → ℕ)
    (R : SimpleGraph (Dot I)) (r : I → Row I) (n : ℕ) : SimpleGraph (Dot I) where
  Adj a b := (R.Adj a b ∧ (a.1 = b.1 ∨ (level a.1 ≤ n ∧ level b.1 ≤ n))) ∨
    newEdge o P level R r n a b ∨ newEdge o P level R r n b a
  symm := ⟨by
    rintro a b (⟨h,e|⟨u,v⟩⟩|h|h)
    · exact .inl ⟨h.symm,.inl e.symm⟩
    · exact .inl ⟨h.symm,.inr ⟨v,u⟩⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨by
    rintro a (h|h|h)
    · exact (R.irrefl h.1)
    all_goals have := h.1; have := h.2.1; omega⟩

theorem layer_agree : AgreeOn (layer o P level R r n) R {i | level i ≤ n} := by
  intro a b ha hb
  change level a.1 ≤ n at ha
  change level b.1 ≤ n at hb
  simp [layer, newEdge,ha,hb, show level a.1 ≠ n+1 by omega,show level b.1 ≠ n+1 by omega]

private theorem layer_cross {a b : Dot I} (ha : level a.1 = n+1) (hb : level b.1 ≤ n)
    (ok : Allowed o P level R a.1 (r a.1)) :
    (layer o P level R r n).Adj a b ↔ b ∈ (if a.2 then (r a.1).2 else (r a.1).1) := by
  have ne : a.1 ≠ b.1 := by intro e; rw [e] at ha; omega
  simp [layer,newEdge,ne,ha,hb,ok,show level b.1 ≠ n+1 by omega]

theorem layer_lists {i} (hi : level i = n+1) (ok : Allowed o P level R i (r i)) :
    Lists level (layer o P level R r n) i (r i) := by
  intro a ha
  have le : level a.1 ≤ n := by omega
  exact ⟨layer_cross hi le ok,layer_cross hi le ok⟩

theorem layer_sparse {a b : Dot I} (ha : level a.1 = n+1)
    (h : (layer o P level R r n).Adj a b) :
    a.1 = b.1 ∨ b ∈ (r a.1).1 ∨ b ∈ (r a.1).2 := by
  rcases h with ⟨_,h|h⟩|⟨_,_,_,h⟩|h
  · exact .inl h
  · have := h.1; omega
  · split at h <;> simp [h]
  · have := h.2.1; omega

private theorem linked_new {i j : I} {b c : Bool} (hi : n < level i) (ne : i ≠ j)
    (h : (layer o P level R r n).Adj (i,b) (j,c)) :
    level i = n+1 ∧ level j ≤ n ∧ Allowed o P level R i (r i) := by
  rcases h with ⟨_,h|h⟩|h|h
  · exact (ne h).elim
  · exact (hi.not_ge h.1).elim
  · exact ⟨h.1,h.2.1,h.2.2.1⟩
  exact (hi.not_ge h.2.1).elim

private theorem same_pair {S : SimpleGraph (Dot I)} (hr : Basic o R) (hs : Basic o S)
    (a b : Dot I) (eq : a.1 = b.1) :
    (layer o P level R r n).Adj a b ↔ S.Adj a b := by
  have h : R.Adj a b ↔ S.Adj a b :=
    ⟨fun e => (hr.same a b (congrArg o eq) e).symm ▸ hs.pair a,
     fun e => (hs.same a b (congrArg o eq) e).symm ▸ hr.pair a⟩
  by_cases e : level b.1 = n+1 <;> simp [layer, newEdge, eq, h, e]

/-- Each finite configuration with links between all pairs lies in an old
layer or sees a single requested row. Its validity follows from that witness. -/
theorem layer_valid (rich : Rich o) (hr : Valid o P R) :
    Valid o P (layer o P level R r n) := by
  apply valid_of_cliques rich
  intro D _ link
  by_cases old : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → level i ≤ n
  · refine ⟨R, hr, fun a b ha hb => ?_⟩
    by_cases e : a.1 = b.1
    · exact (same_pair hr.1 hr.1 a b e).symm
    exact (layer_agree a b (old _ ha _ hb e) (old _ hb _ ha (Ne.symm e))).symm
  push Not at old
  obtain ⟨i, hi, j, hj, ne, late⟩ := old
  obtain ⟨_, _, h⟩ := link i hi j hj ne
  obtain ⟨eq, _, ok⟩ := linked_new late ne h
  have early (k) (hk : k ∈ D) (ne : k ≠ i) : level k ≤ n := by
    obtain ⟨_, _, g⟩ := link i hi k hk ne.symm
    exact (linked_new late ne.symm g).2.1
  have row := layer_lists eq ok
  obtain ⟨S, hs, agree, lists⟩ := ok
  have cross (a b : Dot I) (e : a.1 = i) (lt : level b.1 < level i) :
      S.Adj a b ↔ (layer o P level R r n).Adj a b := by
    rcases a with ⟨k, _|_⟩ <;> change k = i at e <;> subst k
    · exact (lists b lt).1.trans (row b lt).1.symm
    · exact (lists b lt).2.trans (row b lt).2.symm
  refine ⟨S, hs, fun a b ha hb => ?_⟩
  by_cases e : a.1 = b.1
  · exact (same_pair hr.1 hs.1 a b e).symm
  by_cases ea : a.1 = i
  · exact cross a b ea (by rw [eq]; exact Nat.lt_succ_of_le (early _ hb (fun h => e (ea.trans h.symm))))
  have le := early _ ha ea
  by_cases eb : b.1 = i
  · rw [S.adj_comm, SimpleGraph.adj_comm (G := layer o P level R r n)]
    exact cross b a eb (by rw [eq]; exact Nat.lt_succ_of_le le)
  have le' := early _ hb eb
  exact (agree a b (show level a.1 < level i by omega) (show level b.1 < level i by omega)).trans
    (layer_agree a b le le').symm

end VCSimpler.FO.TriangleGraph.Wide
