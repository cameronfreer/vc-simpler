module

public import VCSimpler.FO.TriangleAttach
public import VCSimpler.FO.TriangleStep
public import VCSimpler.FO.TriangleChain
public import VCSimpler.FO.TriangleWitness

/-! # Realizing the coded predicates over arbitrary countable centers -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame

variable {X : Type} {o : ℕ → X} {R L : SimpleGraph Dot} {P : Tests (Vertex X)}

private theorem initial (rich : Rich o) : Valid o P blank := by
  refine ⟨basic_blank o, ?_⟩
  rintro k hk c a b ⟨inj, pairs, links⟩
  choose d hc ha hb using fun i => (basic_blank o).tri rich (pairs i).1 (pairs i).2
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have diff : (d i).1 ≠ (d j).1 := fun e => ne (inj (by rw [hc i, hc j, e]))
  have none (x y : Dot) (hx : x.1 = (d i).1) (hy : y.1 = (d j).1) :
      ¬ (graph o blank).Adj (.inr x) (.inr y) := by
    change ¬ blank.Adj x y
    rw [blank_adj]
    rintro rfl
    exact diff (hx.symm.trans hy)
  have h := links i j ne
  rw [ha i,hb i,ha j,hb j] at h
  unfold Links at h
  split at h <;> simp only [Set.mem_ofPred_eq, none (d i) (d j) rfl rfl,
    none (mate (d i)) (d j) rfl rfl, none (d i) (mate (d j)) rfl rfl,
    none (mate (d i)) (mate (d j)) rfl rfl, false_and, false_or] at h

private def tips (A : Set (Vertex X)) : Set Dot := Sum.inr ⁻¹' A

private theorem perform {D A B : Set (Vertex X)} {n : ℕ}
    (rich : Rich o) (h : Valid o P R) (hl : Basic o L) (eq : Agree R L n)
    (early : ∀ a : Dot, Sum.inr a ∈ D → a.1 < n)
    (closed : ClosedTips (graph o L) D) (sa : A ⊆ D) (sb : B ⊆ D)
    (ia : Independent (graph o L) A) (ib : Independent (graph o L) B)
    (dis : Disjoint A B) (foreign : ∀ a ∈ A ∪ B, ¬ (graph o L).Adj (.inl (o n)) a)
    (ok : ∀ k, 6 ≤ k → ∀ i c, NewTest (graph o L) D A B (.inl (o n)) (k := k) i c → P k c) :
    Valid o P (put R n (tips A) (tips B)) := by
  have ind {U : Set (Vertex X)} (sub : U ⊆ D) (indep : Independent (graph o L) U) :
      Independent R (tips U) := by
    intro a ha b hb e
    exact indep (x := .inr a) ha (y := .inr b) hb
      ((eq a b (early _ (sub ha)) (early _ (sub hb))).mp e)
  have hs := basic_put (n := n) h.1 (ind sa ia) (ind sb ib) (dis.preimage Sum.inr)
    (fun a ha => foreign (.inr a) ha)
  refine ⟨hs, sound_attach rich h.1 hs hl h.2 put_out ?_ put_row early closed sa sb ok⟩
  exact fun a b ha hb => (put_out a b ha.ne hb.ne).trans (eq a b ha hb)

/-- A request for finitely many tips can be scheduled after they all appear. -/
theorem extension_of_stages (rich : Rich o) (r : ℕ → Row)
    (book : ∀ x s m, ∃ n, m ≤ n ∧ o n = x ∧ r n = s)
    (valid : Valid o P L)
    (stage : ∀ n, ∃ R, Valid o P R ∧ Agree R L n ∧
      ((∃ S, Valid o P S ∧ Agree S R n ∧ Lists S n (r n)) → Lists L n (r n))) :
    T3 (graph o L) P := by
  classical
  intro x hx D A B small closed sa sb ia ib dis foreign ok
  obtain ⟨x,rfl⟩ := (valid.1.owner rich _).mp hx
  have fin : (tips D).Finite := small.preimage Sum.inr_injective.injOn
  have fa : (tips A).Finite := fin.subset (Set.preimage_mono sa)
  have fb : (tips B).Finite := fin.subset (Set.preimage_mono sb)
  obtain ⟨m,hm⟩ := (fin.image Prod.fst).bddAbove
  obtain ⟨n,late,ho,listed⟩ := book x (fa.toFinset, fb.toFinset) (m+1)
  have early (a : Dot) (ha : Sum.inr a ∈ D) : a.1 < n :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (hm ⟨a, ha, rfl⟩)) late
  subst x
  obtain ⟨R,hr,eq,run⟩ := stage n
  have good := perform rich hr valid.1 eq early closed sa sb ia ib dis foreign ok
  have ans : Lists L n (r n) := by
    refine run ⟨_,good,fun a b ha hb => put_out a b ha.ne hb.ne,?_⟩
    intro a ha
    rw [listed]
    simpa only [Set.Finite.mem_toFinset] using
      (put_row (R := R) (A := tips A) (B := tips B) a ha.ne)
  refine ⟨_,_,valid.1.placed (n,false), fun h => (lt_irrefl n) (early _ h),
    fun h => (lt_irrefl n) (early _ h),?_⟩
  intro z hz
  obtain ⟨u,v,hu,tri,_⟩ := closed z hz
  obtain ⟨a,_,rfl,_⟩ := valid.1.tri rich hu tri
  have result := ans a (early a hz)
  rw [listed] at result
  simp only [Set.Finite.mem_toFinset] at result
  exact result

/-- The test table on lists of centers is arbitrary. Values on other lists
are never consulted. The set of centers is exactly the left summand. -/
theorem realize [Countable X] [Nonempty X] (P : Tests (Vertex X)) :
    ∃ G : SimpleGraph (Vertex X), Laws G ∧ (∀ v, Owner G v ↔ ∃ x, v = .inl x) ∧
      Sound G P ∧ Complete G P ∧ T3 G P := by
  classical
  obtain ⟨o,r,rich,book⟩ := schedule (X := X)
  obtain ⟨L,valid,stage⟩ := build (P := P) rich r ⟨blank,initial rich⟩
  have laws := valid.1.laws rich
  have ext := extension_of_stages rich r book valid stage
  exact ⟨_, laws, valid.1.owner rich, valid.2, ext.complete laws, ext⟩

end VCSimpler.FO.TriangleGraph.Frame
