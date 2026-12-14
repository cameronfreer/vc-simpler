module

public import VCSimpler.FO.AuxiliaryCutLiftConcreteStart

/-! # From continuation of marked cuts to a lifting strategy -/

@[expose] public section

namespace VCSimpler.FO

namespace Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival Survival.StableMatch Restriction Unsigned.System

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}


open FiniteClosure

/-- The block request is fixed before the other player chooses an extension. -/
theorem forth (adv : Advance A B c d hp hq e)
    (w) (hw : Good A B c d hp hq e w)
    (D : Finset M) (hd : ∀ x ∈ D, x ∉ Exceptional.unused M) :
    ∃ U : Finset (Point A p), ∀ m, w.block ≤ m → U ⊆ univ.map m.left →
      ∃ v, Good A B c d hp hq e v ∧ w ≤ v ∧ v.block ≤ m ∧ ∀ x ∈ D, ∃ y, v.rel x y := by
  obtain ⟨C,rfl⟩ := hw
  obtain ⟨U,_,request⟩ := cut_request c hp C.left.fin
    (fun x hx => (Exceptional.named_iff x).mpr ⟨_,C.left.keep x hx⟩) D hd
  refine ⟨U,?_⟩
  intro m le sub
  choose r hr using fun x => Quotient.exists_rep (m.left x)
  choose t ht using fun x => Quotient.exists_rep (m.right x)
  obtain ⟨a,ha⟩ := request hr m.closed sub
  obtain ⟨b,hb⟩ := enumerated_steps d hq ht ((m.part _).mp m.closed)
  obtain ⟨j,st⟩ := onMatch c d hp hq m r t hr ht
  obtain ⟨i,hi,⟨z⟩⟩ := adv C m le r t hr ht (max j (max a b))
  let P := continuation C.dom p (univ.image r) i
  let T := continuation (C.dom ∪ (D : Set M)) p (univ.image r) i
  have cut : FullCut p (univ.image r) i T := (ha i (by omega)).1
  have low : insert (p i) (C.dom ∪ (supportAt (univ.image r) i : Set M)) ⊆ P :=
    subset_carrier _ _
  have big : insert (p i) ((C.dom ∪ (D : Set M)) ∪
      (supportAt (univ.image r) i : Set M)) ⊆ T := subset_carrier _ _
  have inc : P ⊆ T := by
    apply carrier_least cut.closed
    rintro x (rfl|hx|hx)
    · exact big (.inl rfl)
    · exact big (.inr (.inl (.inl hx)))
    · exact big (.inr (.inr hx))
  have ends (x : P) (hx : x.val ∈ supportAt (univ.image r) i) :
      z.f x ∈ supportAt (univ.image t) i := by
    rw [← places_eq] at hx ⊢
    rw [z.agrees x hx]
    exact Subtype.property _
  have covers (y) (hy : y ∈ supportAt (univ.image t) i) : y ∈ Set.range z.f := by
    rw [← places_eq] at hy
    obtain ⟨x,hx⟩ := z.top.surjective ⟨y,hy⟩
    have h : x.val ∈ P := low (.inr (.inr (by rw [← places_eq]; exact x.property)))
    exact ⟨⟨x.val,h⟩,(z.agrees _ x.property).trans (congrArg Subtype.val hx)⟩
  obtain ⟨g,mg,old,right⟩ := cut.fill A B e hp hq inc (carrier_closed A.toLocalLaws _ _)
    z.matched z.orders (low (.inl rfl)) (z.path _ rfl) (fun _ hx => low (.inr (.inr hx)))
    ends covers
  let C' : Cut A B c d hp hq e := {
    block := m, r := r, t := t, hr := hr, ht := ht, height := i, dom := T, map := g
    left := cut, right := right, matched := mg
    stable := by
      intro u hu
      obtain ⟨P',l,h,_⟩ := st u (by omega)
      exact ⟨P',l,h⟩
    leftStep := fun u hu => (ha u (by omega)).2
    rightStep := fun u hu => hb u (by omega)
    top := z.top, carries := z.carries
    agrees := by
      intro x hx
      have h : x.val ∈ P := low (.inr (.inr (by rw [← places_eq]; exact hx)))
      exact (old ⟨_,h⟩).trans (z.agrees _ hx) }
  refine ⟨C'.view,⟨C',rfl⟩,?_,le_refl m,?_⟩
  · intro x y h
    obtain ⟨hx,rfl⟩ := (C.view_rel x y).mp h
    have h : x ∈ P := low (.inr (.inl hx))
    exact (C'.view_rel _ _).mpr ⟨inc h,(old ⟨_,h⟩).trans (z.old _ hx)⟩
  · intro x hx
    have h : x ∈ T := big (.inr (.inl (.inr hx)))
    exact ⟨_,(C'.view_rel _ _).mpr ⟨h,rfl⟩⟩

def strategy (l : Advance A B c d hp hq e) (r : Advance B A d c hq hp e.symm) :
    Strategy M N (system (l := A) c hp) (system (l := B) d hq) where
  good := Good A B c d hp hq e
  start := initial c d hp hq e
  forth := forth l
  back := by
    intro w hw D hd
    obtain ⟨U,go⟩ := forth r w.flip ((good_flip w).mp hw) D hd
    refine ⟨U,?_⟩
    intro m le sub
    obtain ⟨v,hv,wv,vm,hit⟩ := go m.flip (BlockMatch.flip_mono le) sub
    exact ⟨v.flip,(good_flip v.flip).mpr hv,fun _ _ a => wv a,BlockMatch.flip_mono vm,hit⟩

def Continuation : Prop :=
  ∀ {M N : Type} [Countable M] [Countable N] [lang.Structure M] [lang.Structure N]
    [DecidableEq M] [DecidableEq N] (A : Laws M) (B : Laws N)
    (c : A.order.Cofinal) (d : B.order.Cofinal) {p : ℕ → M} {q : ℕ → N}
    [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    (hp : MarkedPath p) (hq : MarkedPath q) (e : ThresholdIso A.order B.order),
    Advance A B c d hp hq e

theorem extension (step : Continuation) : CutLift.Extension := by
  intro M N _ _ _ _ A B c d p q hp hq
  obtain ⟨e⟩ := A.order.exists_thresholdIso B.order
    ((A.order.tailCase_empty_iff.mpr c).trans (B.order.tailCase_empty_iff.mpr d).symm)
  exact ⟨strategy (step A B c d hp hq e) (step B A d c hq hp e.symm)⟩

end Auxiliary.CutLift.Concrete

end VCSimpler.FO
