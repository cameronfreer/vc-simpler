module

public import VCSimpler.FO.AuxiliaryEffectiveAge
public import TauCeti.Computability.Enumeration.Range
import Mathlib.Logic.Equiv.Fintype

/-! # Effective finite extensions over a named graph tuple

We use the size and bit mask of the graph age. The old graph is always
an initial segment. An extension request can identify vertices outside
the named tuple with vertices already present.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open EffectiveAge AgeProof

abbrev Code := ℕ × ℕ

def Valid (p : Code) := InAge (graph p)

def edge (p : Code) (i j : ℕ) : Bool := decide (i ≠ j) && bit p.2 i j

theorem edge_iff (p : Code) (i j : Fin p.1) :
    edge p i j = true ↔ (graph p).Adj i j := by
  simp [edge, graph, Fin.ext_iff]

def Initial (p q : Code) : Prop :=
  p.1 ≤ q.1 ∧ ∀ i < p.1, ∀ j < p.1, edge p i j = edge q i j

variable {p q r : Code}

theorem Initial.refl (p : Code) : Initial p p := ⟨le_rfl,fun _ _ _ _ => rfl⟩

theorem Initial.trans (a : Initial p q) (b : Initial q r) : Initial p r :=
  ⟨a.1.trans b.1,fun i hi j hj => (a.2 i hi j hj).trans
    (b.2 i (hi.trans_le a.1) j (hj.trans_le a.1))⟩

def Initial.emb (a : Initial p q) : graph p ↪g graph q where
  toEmbedding := Fin.castLEEmb a.1
  map_rel_iff' := by
    intro i j
    rw [← edge_iff,← edge_iff,a.2 i i.isLt j j.isLt]
    rfl

theorem initial_of_emb (e : graph p ↪g graph q) (h : ∀ i, (e i).val = i.val) :
    Initial p q := by
  refine ⟨by simpa using Fintype.card_le_of_embedding e.toEmbedding,?_⟩
  intro i hi j hj
  have a := e.map_rel_iff (a := ⟨i,hi⟩) (b := ⟨j,hj⟩)
  rw [← edge_iff,← edge_iff,h,h] at a
  exact Bool.eq_iff_iff.mpr a.symm

/-- The first n positions are named. All other images are free. -/
def Over (n : ℕ) (p q : Code) : Prop :=
  ∃ e : graph p ↪g graph q, ∀ i, i.val < n → (e i).val = i.val

private def fits (n : ℕ) (p q : Code) (l : List ℕ) : Prop :=
  ∀ i < p.1, l.getD i 0 < q.1 ∧ (i < n → l.getD i 0 = i) ∧
    ∀ j < p.1, (l.getD i 0 = l.getD j 0 → i = j) ∧
      edge p i j = edge q (l.getD i 0) (l.getD j 0)

private theorem over_iff (n : ℕ) (p q : Code) :
    Over n p q ↔ ∃ l, fits n p q l := by
  constructor
  · rintro ⟨e,h⟩
    let l := List.ofFn fun i => (e i).val
    have get (i : ℕ) (hi : i < p.1) : l.getD i 0 = (e ⟨i,hi⟩).val := by
      simp [l,List.getD,hi]
    refine ⟨l,fun i hi => ?_⟩
    rw [get i hi]
    refine ⟨(e ⟨i,hi⟩).isLt,h ⟨i,hi⟩,fun j hj => ?_⟩
    rw [get j hj]
    refine ⟨fun eq => congrArg Fin.val (e.injective (Fin.ext eq)),?_⟩
    exact Bool.eq_iff_iff.mpr ((edge_iff p ⟨i,hi⟩ ⟨j,hj⟩).trans
      (e.map_rel_iff.symm.trans (edge_iff q _ _).symm))
  · rintro ⟨l,h⟩
    let f (i : Fin p.1) : Fin q.1 := ⟨l.getD i 0,(h _ i.isLt).1⟩
    have inj : Function.Injective f := fun i j eq => Fin.ext
      (((h i i.isLt).2.2 j j.isLt).1 (congrArg Fin.val eq))
    refine ⟨⟨⟨f,inj⟩,?_⟩,fun i => (h i i.isLt).2.1⟩
    intro i j
    change (graph q).Adj (f i) (f j) ↔ _
    rw [← edge_iff,← edge_iff,((h i i.isLt).2.2 j j.isLt).2]

section Computability

variable {α : Type} [Primcodable α]

private theorem ball {b : α → ℕ} {R : α → ℕ → Prop} (hb : Primrec b)
    (h : PrimrecPred fun x : α × ℕ => R x.1 x.2) :
    PrimrecPred fun x => ∀ i < b x, R x i := by
  have hr : PrimrecRel fun i x => R x i := h.comp (Primrec.snd.pair .fst)
  exact (hr.forall_mem_list.comp (Primrec.list_range.comp hb) .id).of_eq
    fun _ => by simp

private theorem implies {P Q : α → Prop} (h : PrimrecPred P) (k : PrimrecPred Q) :
    PrimrecPred fun x => P x → Q x :=
  (h.not.or k).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

theorem primrec_edge {p : α → Code} {i j : α → ℕ} (hp : Primrec p)
    (hi : Primrec i) (hj : Primrec j) : Primrec fun x => edge (p x) (i x) (j x) := by
  have b := Primrec.nat_testBit.comp (Primrec.snd.comp hp) (Primrec₂.natPair.comp
      (Primrec.nat_min.comp hi hj) (Primrec.nat_max.comp hi hj))
  exact Primrec.and.comp (Primrec.eq.comp hi hj).not.decide b

theorem primrec_initial : PrimrecRel Initial := by
  refine PrimrecPred.and (Primrec.nat_le.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)) ?_
  apply ball (Primrec.fst.comp .fst)
  apply ball (Primrec.fst.comp (Primrec.fst.comp .fst))
  exact Primrec.eq.comp
    (primrec_edge (Primrec.fst.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst) .snd)
    (primrec_edge (Primrec.snd.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst) .snd)

private theorem primrec_fits {n : α → ℕ} {p q : α → Code} {l : α → List ℕ}
    (hn : Primrec n) (hp : Primrec p) (hq : Primrec q) (hl : Primrec l) :
    PrimrecPred fun x => fits (n x) (p x) (q x) (l x) := by
  have get := (Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd
  unfold fits
  apply ball (Primrec.fst.comp hp)
  refine (Primrec.nat_lt.comp get (Primrec.fst.comp (hq.comp .fst))).and
    ((implies (Primrec.nat_lt.comp .snd (hn.comp .fst)) (Primrec.eq.comp get .snd)).and ?_)
  apply ball (Primrec.fst.comp (hp.comp .fst))
  have gi := get.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have gj : Primrec fun x : (α × ℕ) × ℕ => (l x.1.1).getD x.2 0 := (Primrec.list_getD 0).comp ((hl.comp Primrec.fst).comp Primrec.fst) Primrec.snd
  exact (implies (Primrec.eq.comp gi gj) (Primrec.eq.comp (Primrec.snd.comp .fst) .snd)).and
    (Primrec.eq.comp (primrec_edge ((hp.comp .fst).comp .fst) (Primrec.snd.comp .fst) .snd)
      (primrec_edge ((hq.comp .fst).comp .fst) gi gj))

theorem re_over : REPred fun z : ℕ × Code × Code => Over z.1 z.2.1 z.2.2 := by
  have h : PrimrecPred fun x : (ℕ × Code × Code) × List ℕ =>
      fits x.1.1 x.1.2.1 x.1.2.2 x.2 :=
    primrec_fits (Primrec.fst.comp .fst) (Primrec.fst.comp (Primrec.snd.comp .fst))
      (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd
  exact (REPred.exists h.computablePred.to_re).of_eq fun z => (over_iff z.1 z.2.1 z.2.2).symm

theorem preimage {β : Type} [Primcodable β] {P : β → Prop} (h : ComputablePred P)
    {f : α → β} (hf : Computable f) : ComputablePred fun x => P (f x) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun x => d (f x),hd.comp hf⟩

/-- Uniform search for a finite extension in a total enumerable relation. -/
theorem select [Nonempty α] [DecidableEq α] {R : α × Code → Prop}
    (h : REPred R) (total : ∀ a, ∃ b, R (a,b)) :
    ∃ f : α → Code, Computable f ∧ ∀ a, R (a,f a) := by
  let S : Set (α × Code) := {x | R x}
  obtain ⟨b,hb⟩ := total (Classical.arbitrary α)
  obtain ⟨u,hu,eq⟩ := REPred.exists_computable_range (S := S) h ⟨(_,b),hb⟩
  have ex (a : α) : ∃ n, (u n).1 = a := by
    obtain ⟨b,hb⟩ := total a
    obtain ⟨n,hn⟩ : (a,b) ∈ Set.range u := eq.symm ▸ (show (a,b) ∈ S from hb)
    exact ⟨n,congrArg Prod.fst hn⟩
  have chk : ComputablePred fun z : α × ℕ => (u z.2).1 = z.1 :=
    preimage (Primrec.eq (α := α)).computablePred
      ((Computable.fst.comp (hu.comp .snd)).pair .fst)
  have found : Computable fun a => Nat.find (ex a) :=
    Computable.find (P := fun a n => (u n).1 = a) chk ex
  refine ⟨_,Computable.snd.comp (hu.comp found),fun a => ?_⟩
  have mem : u (Nat.find (ex a)) ∈ S := eq ▸ Set.mem_range_self _
  have t : ((u (Nat.find (ex a))).1,(u (Nat.find (ex a))).2) ∈ S := mem
  rw [Nat.find_spec (ex a)] at t
  exact t

end Computability

end VCSimpler.FO.Auxiliary.PrimeEffective
