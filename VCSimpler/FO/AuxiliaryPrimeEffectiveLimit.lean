module

public import VCSimpler.FO.AuxiliaryPrimeEffectiveChain

/-! # The limit of an effective chain of finite graphs

The adjacency of i and j is settled at stage max i j + 1.
The extension property makes the limit isomorphic to the given
weakly homogeneous graph, by a separate semantic construction.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open EffectiveAge AgeProof

variable {p : ℕ → Code} {w : Code → Code} {G : SimpleGraph ℕ}

def limit (p : ℕ → Code) : SimpleGraph ℕ where
  Adj i j := edge (p (max i j + 1)) i j = true
  symm := by
    constructor
    intro i j h
    simpa only [edge,bit,max_comm j i,min_comm j i,show (j ≠ i) ↔ (i ≠ j) from ne_comm] using h
  loopless := ⟨by simp [edge]⟩

/-- Equality is already computable on ℕ, so adjacency suffices for
the atomic diagram in the pure graph language. -/
def ComputableAdjacency (G : SimpleGraph ℕ) : Prop :=
  ComputablePred fun z : ℕ × ℕ => G.Adj z.1 z.2

theorem primrec_limit (hp : Primrec p) :
    PrimrecPred fun z : ℕ × ℕ => (limit p).Adj z.1 z.2 :=
  Primrec.eq.comp
    (primrec_edge (hp.comp (Primrec.succ.comp Primrec.nat_max)) .fst .snd) (.const true)

theorem computable_limit (cp : Computable p) : ComputableAdjacency (limit p) := by
  have read : Primrec fun z : Code × ℕ × ℕ => edge z.1 z.2.1 z.2.2 :=
    primrec_edge .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  have stage : Primrec fun z : ℕ × ℕ => max z.1 z.2 + 1 :=
    Primrec.succ.comp Primrec.nat_max
  exact ComputablePred.computable_iff.mpr
    ⟨_,read.to_comp.comp ((cp.comp stage.to_comp).pair .id),rfl⟩

namespace Chain

variable (c : Chain G w p)

include c in
theorem settled (s : ℕ) (x y : Fin (p s).1) :
    (limit p).Adj x.val y.val ↔ (graph (p s)).Adj x y := by
  let n := max x.val y.val + 1
  have hx : x.val < (p n).1 := (Nat.lt_succ_of_le (le_max_left _ _)).trans_le (c.size n)
  have hy : y.val < (p n).1 := (Nat.lt_succ_of_le (le_max_right _ _)).trans_le (c.size n)
  change edge (p n) x y = true ↔ _
  rw [← edge_iff,(c.mono (le_max_left n s)).2 _ hx _ hy,
    (c.mono (le_max_right n s)).2 _ x.isLt _ y.isLt]

/-- A copy of a witness is needed to choose the orbit, but only the
images of the shorter named tuple must be retained at later steps. -/
private abbrev Position (G : SimpleGraph ℕ) (w : Code → Code) (p : ℕ → Code) :=
  Σ i, graph (w (p i)) ↪g G

private def rel (a : Position G w p) (x y : ℕ) : Prop :=
  ∃ i : Fin (w (p a.1)).1, i.val < (p a.1).1 ∧ i.val = x ∧ a.2 i = y

include c

private theorem pair (a : Position G w p) {x y z t : ℕ}
    (h : rel a x y) (k : rel a z t) :
    (x = z ↔ y = t) ∧ ((limit p).Adj x z ↔ G.Adj y t) := by
  obtain ⟨i,hi,rfl,rfl⟩ := h
  obtain ⟨j,hj,rfl,rfl⟩ := k
  have u := (c.witness a.1).1
  refine ⟨Fin.ext_iff.symm.trans a.2.injective.eq_iff.symm,?_⟩
  rw [a.2.map_rel_iff]
  exact (c.settled a.1 ⟨i,hi⟩ ⟨j,hj⟩).trans u.emb.map_rel_iff.symm

private theorem back (m : Models G) (weak : GraphAge.WeaklyHomogeneous G)
    (a : Position G w p) (y : ℕ) :
    ∃ b : Position G w p, a.1 < b.1 ∧ rel a ≤ rel b ∧ ∃ x, rel b x y := by
  obtain ⟨q,h,hq,j,orbit⟩ := cover weak m a.2 y
  obtain ⟨n,lt,e,fix⟩ := c.extension a.1 q hq h
  obtain ⟨v⟩ := (inAge_iff m).mp (c.witness n).2.2.1
  let d := (c.witness n).1.emb
  obtain ⟨σ,hit,old⟩ := orbit (v.comp (d.comp e))
  refine ⟨⟨n,σ.toEmbedding.comp v⟩,lt,?_,_,d (e j),(e j).isLt,rfl,hit⟩
  rintro _ _ ⟨i,hi,rfl,rfl⟩
  have eq : (e (h.emb i)).val = i.val := fix (h.emb i) hi
  exact ⟨d (e (h.emb i)),(e _).isLt,eq,old i⟩

/-- The target is enumerated by the back moves. Strict increase of
the stage indices simultaneously covers every source vertex. -/
theorem isomorphic (m : Models G) (weak : GraphAge.WeaklyHomogeneous G) :
    Nonempty (limit p ≃g G) := by
  classical
  obtain ⟨v⟩ := (inAge_iff m).mp (c.witness 0).2.2.1
  choose next grow keep reach using c.back m weak
  let a : ℕ → Position G w p := Nat.rec ⟨0,v⟩ fun n z => next z n
  have high (n : ℕ) : n ≤ (a n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact ih.trans_lt (grow (a n) n)
  have mono : Monotone fun n => rel (a n) :=
    monotone_nat_of_le_succ fun n => keep (a n) n
  have hit (x : ℕ) : ∃ y i, rel (a i) x y := by
    have hx : x < (p (a (x+1)).1).1 := (high (x+1)).trans (c.size _)
    exact ⟨_,x+1,⟨x,hx.trans (c.witness _).2.1⟩,hx,rfl,rfl⟩
  choose f i hi using hit
  have both (x y : ℕ) : (x = y ↔ f x = f y) ∧
      ((limit p).Adj x y ↔ G.Adj (f x) (f y)) :=
    c.pair (a (max (i x) (i y))) (mono (le_max_left _ _) _ _ (hi x))
      (mono (le_max_right _ _) _ _ (hi y))
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ => (both _ _).1.mpr,fun y => ?_⟩
    obtain ⟨x,hx⟩ : ∃ x, rel (a (y+1)) x y := reach (a y) y
    exact ⟨x,(c.pair (a (max (i x) (y+1))) (mono (le_max_left _ _) _ _ (hi x))
      (mono (le_max_right _ _) _ _ hx)).1.mp rfl⟩
  exact ⟨⟨Equiv.ofBijective f bij,fun {x y} => (both x y).2.symm⟩⟩

end Chain

end VCSimpler.FO.Auxiliary.PrimeEffective
