module

public import VCSimpler.FO.AuxiliaryCutFinish

/-! # Prescribed end blocks for matched cuts (Lemma 3.10) -/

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

variable [Countable M] [Countable N]

/-- The source request is a closed block fixed before choosing its image.
Any larger prescribed match can be lifted exactly, at arbitrarily late levels. -/
theorem Cut.exact_forth (C : Cut A B c d hp hq e)
    (D : Finset M) (hd : ∀ x ∈ D, x ∉ Exceptional.unused M) :
    ∃ U : Finset (Point A p), (system (l := A) c hp).data.part U ∧
      univ.map C.block.left ⊆ U ∧
      ∀ m, C.block ≤ m → U ⊆ univ.map m.left → ∀ n : ℕ,
      ∃ E : Cut A B c d hp hq e, C.view ≤ E.view ∧ E.block = m ∧
        n ≤ E.height ∧ (D : Set M) ⊆ E.dom := by
  obtain ⟨U,_,request⟩ := cut_request c hp C.left.fin
    (fun x hx => (Exceptional.named_iff x).mpr ⟨_,C.left.keep x hx⟩) D hd
  obtain ⟨W,part,sub⟩ := (system (l := A) c hp).cover (U ∪ univ.map C.block.left)
  obtain ⟨uw,oldBlock⟩ := union_subset_iff.mp sub
  refine ⟨W,part,oldBlock,?_⟩
  intro m le wm n
  have sub := uw.trans wm
  have adv := continuation_exists A B c d hp hq e
  choose r hr using fun x => Quotient.exists_rep (m.left x)
  choose t ht using fun x => Quotient.exists_rep (m.right x)
  obtain ⟨a,ha⟩ := request hr m.closed sub
  obtain ⟨b,hb⟩ := enumerated_steps d hq ht ((m.part _).mp m.closed)
  obtain ⟨j,st⟩ := onMatch c d hp hq m r t hr ht
  obtain ⟨i,hi,⟨z⟩⟩ := adv C m le r t hr ht (max n (max j (max a b)))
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
  refine ⟨C',?_,rfl,(le_max_left _ _).trans hi,fun _ hx => big (.inr (.inl (.inr hx)))⟩
  intro x y h
  obtain ⟨hx,rfl⟩ := (C.view_rel x y).mp h
  have h : x ∈ P := low (.inr (.inl hx))
  exact (C'.view_rel _ _).mpr ⟨inc h,(old ⟨_,h⟩).trans (z.old _ hx)⟩

/-- A version for the abstract match, retaining the entire chosen block map. -/
theorem exact_forth (w) (hw : Good A B c d hp hq e w)
    (D : Finset M) (hd : ∀ x ∈ D, x ∉ Exceptional.unused M) :
    ∃ U : Finset (Point A p), ∀ m, w.block ≤ m → U ⊆ univ.map m.left →
      ∃ v, Good A B c d hp hq e v ∧ w ≤ v ∧ v.block = m ∧ ∀ x ∈ D, ∃ y, v.rel x y := by
  obtain ⟨C,rfl⟩ := hw
  obtain ⟨U,_,_,go⟩ := C.exact_forth D hd
  refine ⟨U,?_⟩
  intro m le sub
  obtain ⟨E,ext,eq,_,hit⟩ := go m le sub 0
  exact ⟨E.view,⟨E,rfl⟩,ext,eq,fun x hx => ⟨_,(E.view_rel _ _).mpr ⟨hit hx,rfl⟩⟩⟩

end Auxiliary.CutLift.Concrete

end VCSimpler.FO
