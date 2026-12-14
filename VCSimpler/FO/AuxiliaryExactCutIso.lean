module

public import VCSimpler.FO.AuxiliaryExactCut
public import VCSimpler.FO.AuxiliaryRunIso
import Mathlib.Order.Ideal
import Mathlib.Basic.Denumerable

/-! # Realizing a prescribed survivor isomorphism on every run -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language Finset Survival Survival.StableMatch Unsigned.System
open Exceptional (unused)
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N}

section Limit

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {s : Unsigned.System X} {t : Unsigned.System Y}

/-- The union of the stages, including all the prescribed unused pairs. -/
private theorem limit (A : Laws M) (B : Laws N)
    (m : ℕ → CutLift.Match M N s t) (mono : Monotone m)
    (left : ∀ x, x ∉ unused M → ∃ i y, (m i).rel x y)
    (right : ∀ y, y ∉ unused N → ∃ i x, (m i).rel x y)
    (u : ↥(unused M) ≃ ↥(unused N)) :
    ∃ f : M ≃[lang] N, (∀ x : unused M, f x = (u x).val) ∧
      ∀ i x y, (m i).rel x y → f x = y := by
  have total (x : M) : ∃ y, ∃ i, (m i).full u x y := by
    by_cases hx : x ∈ unused M
    · exact ⟨_,0,.inr ⟨⟨x,hx⟩,rfl,rfl⟩⟩
    obtain ⟨i,y,h⟩ := left x hx
    exact ⟨y,i,.inl h⟩
  choose f hf using total
  have pair {x y a b i j} (h : (m i).full u x y) (k : (m j).full u a b) :
      x = a ↔ y = b :=
    Match.full_pair (Match.full_mono (mono (le_max_left i j)) _ _ h)
      (Match.full_mono (mono (le_max_right i j)) _ _ k)
  have agrees {x y i} (h : (m i).full u x y) : f x = y := by
    obtain ⟨j,k⟩ := hf x
    exact (pair k h).mp rfl
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      obtain ⟨i,h⟩ := hf x
      obtain ⟨j,k⟩ := hf y
      exact (pair h k).mpr eq
    · intro y
      by_cases hy : y ∈ unused N
      · obtain ⟨x,hx⟩ := u.surjective ⟨y,hy⟩
        exact ⟨x,agrees (i := 0) (.inr ⟨x,rfl,congrArg Subtype.val hx⟩)⟩
      obtain ⟨i,x,h⟩ := right y hy
      exact ⟨x,agrees (i := i) (.inl h)⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f bij, map_fun' := fun {_} a => (nomatch a), map_rel' := ?_ },fun x => agrees (i := 0) (.inr ⟨x,rfl,rfl⟩),
    fun i _ _ h => agrees (i := i) (.inl h)⟩
  intro k r a
  choose n hn using fun i => hf (a i)
  exact Match.full_atom (p := m (univ.sup n)) (d := u) A B r a (f ∘ a)
    (fun i => Match.full_mono (mono (le_sup (mem_univ i))) _ _ (hn i))

end Limit

variable [DecidableEq M] [DecidableEq N] {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}

/-- A total map extending a cut sends each of its end edges to the
specified edge at the very same level. -/
theorem Cut.map_edge (C : Cut A B c d hp hq e) (f : M ≃[lang] N)
    (ext : ∀ x y, C.view.rel x y → f x = y) (j : Fin C.block.size) :
    Transport.mapSet f ((C.r j).edge C.height) = (C.t j).edge C.height := by
  have maps (x : ↥(places C.r C.height)) : f x.val = (C.top x).val := by
    have h : x.val ∈ supportAt (univ.image C.r) C.height := by
      rw [← places_eq]; exact x.property
    have mem := (C.left.vertices _ (supportAt_vertex A _ _ h)).mpr h
    exact ext _ _ ((C.view_rel _ _).mpr ⟨mem,C.agrees _ x.property⟩)
  ext y
  rw [Transport.mapSet,mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    let a : ↥(places C.r C.height) := ⟨x,mem_biUnion.mpr ⟨j,mem_univ _,hx⟩⟩
    change f a.val ∈ edges C.t C.height j
    rw [maps a]
    exact (C.carries.inc j a).mp hx
  · intro hy
    let b : ↥(places C.t C.height) := ⟨y,mem_biUnion.mpr ⟨j,mem_univ _,hy⟩⟩
    obtain ⟨a,ha⟩ := C.top.surjective b
    exact ⟨a.val,(C.carries.inc j a).mpr (by rw [ha]; exact hy),
      (maps a).trans (congrArg Subtype.val ha)⟩

variable [Countable M] [Countable N]

/-- Meet all three kinds of requests, including a stage actually displaying
each survivor in the end block. -/
private theorem exhaust
    (φ : Iso (system (l := A) c hp) (system (l := B) d hq))
    (w) (hw : Good A B c d hp hq e w) (aw : Along φ w.block) :
    ∃ m : ℕ → CutLift.Match M N (system (l := A) c hp) (system (l := B) d hq),
      Monotone m ∧ w ≤ m 0 ∧ (∀ i, Good A B c d hp hq e (m i) ∧ Along φ (m i).block) ∧
      (∀ x, x ∉ unused M → ∃ i y, (m i).rel x y) ∧
      (∀ y, y ∉ unused N → ∃ i x, (m i).rel x y) ∧
      ∀ a, ∃ i, a ∈ univ.map (m i).block.left := by
  let P := {v // Good A B c d hp hq e v ∧ Along φ v.block}
  let X := {x : M // x ∉ unused M}
  let Y := {y : N // y ∉ unused N}
  let _ := Encodable.ofCountable (X ⊕ Y ⊕ Point A p)
  let l := continuation_exists A B c d hp hq e
  let r := continuation_exists B A d c hq hp e.symm
  let h := strategy l r
  let D : X ⊕ Y ⊕ Point A p → Order.Cofinal P
    | .inl x => ⟨{v | ∃ y, v.val.rel x.val y},by
        intro v
        obtain ⟨U,go⟩ := h.forth _ v.property.1 {x.val} (by simpa using x.property)
        obtain ⟨b,ab,le,sub,_⟩ := v.property.2.enlarge U ∅
        obtain ⟨z,hz,vz,zb,hit⟩ := go b le sub
        exact ⟨⟨z,hz,fun _ _ xy => ab (zb xy)⟩,hit _ (mem_singleton_self _),vz⟩⟩
    | .inr (.inl y) => ⟨{v | ∃ x, v.val.rel x y.val},by
        intro v
        obtain ⟨U,go⟩ := h.back _ v.property.1 {y.val} (by simpa using y.property)
        obtain ⟨b,ab,le,_,sub⟩ := v.property.2.enlarge ∅ U
        obtain ⟨z,hz,vz,zb,hit⟩ := go b le sub
        exact ⟨⟨z,hz,fun _ _ xy => ab (zb xy)⟩,hit _ (mem_singleton_self _),vz⟩⟩
    | .inr (.inr a) => ⟨{v | a ∈ univ.map v.val.block.left},by
        intro v
        obtain ⟨U,go⟩ := exact_forth _ v.property.1 ∅ (by simp)
        obtain ⟨b,ab,le,sub,_⟩ := v.property.2.enlarge (insert a U) ∅
        obtain ⟨z,hz,vz,rfl,_⟩ := go b le ((subset_insert _ _).trans sub)
        exact ⟨⟨z,hz,ab⟩,sub (mem_insert_self _ _),vz⟩⟩
  let start : P := ⟨w,hw,aw⟩
  let seq := Order.sequenceOfCofinals start D
  have mono : Monotone seq := Order.sequenceOfCofinals.monotone _ _
  refine ⟨fun i => (seq i).val,fun _ _ le => mono le,le_refl w,
    fun i => (seq i).property,?_,?_,?_⟩
  · exact fun x hx => ⟨_,Order.sequenceOfCofinals.encode_mem start D (.inl ⟨x,hx⟩)⟩
  · exact fun y hy => ⟨_,Order.sequenceOfCofinals.encode_mem start D (.inr (.inl ⟨y,hy⟩))⟩
  · exact fun a => ⟨_,Order.sequenceOfCofinals.encode_mem start D (.inr (.inr a))⟩

/-- Lift the prescribed survivor bijection while retaining a given cut,
the order map and the bijection on unused elements. Equality at a single
level is enough to identify the transported run in the quotient. -/
theorem lift_over
    (φ : Iso (system (l := A) c hp) (system (l := B) d hq))
    (w) (hw : Good A B c d hp hq e w) (aw : Along φ w.block)
    (u : ↥(unused M) ≃ ↥(unused N)) :
    ∃ f : M ≃[lang] N, (∀ x y, w.rel x y → f x = y) ∧
      (∀ x : unused M, f x = (u x).val) ∧
      (∀ x : OrderPoint M, f x = (e.toEquiv x).val) ∧ f ∘ p = q ∧
      ∀ (r : Run p) (t : Run q), φ (point A r) = point B t ↔
        ∃ i, Transport.mapSet f (r.edge i) = t.edge i := by
  obtain ⟨m,mono,old,good,left,right,all⟩ := exhaust φ w hw aw
  obtain ⟨f,free,ext⟩ := limit A B m mono left right u
  have path := (Transport.path f hp).unique hq B.order B.nodes B.marks d
  refine ⟨f,fun _ _ h => ext 0 _ _ (old h),free,?_,path,?_⟩
  · intro x
    obtain ⟨i,y,xy⟩ := left x.val (fun bad => bad .order x.property)
    obtain ⟨C,eq⟩ := (good i).1
    have fx := ext i _ _ xy
    rw [← eq] at xy
    obtain ⟨hx,rfl⟩ := (C.view_rel _ _).mp xy
    exact fx.trans (C.matched.orders _ x.property)
  · subst q
    intro r t
    have same : φ (point A r) = point B (Transport.run f r) := by
      obtain ⟨i,hi⟩ := all (point A r)
      obtain ⟨C,eq⟩ := (good i).1
      have along := (good i).2
      rw [← eq] at hi along
      obtain ⟨j,_,hj⟩ := mem_map.mp hi
      have send := C.map_edge f (fun x y h => ext i x y (eq ▸ h)) j
      have key : point B (Transport.run f (C.r j)) = point B (C.t j) :=
        Quotient.sound (show (Transport.run f (C.r j)).meet (C.t j) from ⟨C.height,send⟩)
      have orig : point A (C.r j) = point A r := (C.hr j).trans hj
      rw [← Transport.points_apply f A B,← orig,Transport.points_apply,key]
      exact along ⟨j,(C.hr j).symm,(C.ht j).symm⟩
    rw [same]
    exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

/-- Lemma 3.10 for a specified system isomorphism. -/
theorem lift_prescribed
    (φ : Iso (system (l := A) c hp) (system (l := B) d hq))
    (eq : (unused M).encard = (unused N).encard) :
    ∃ f : M ≃[lang] N, f ∘ p = q ∧
      ∀ (r : Run p) (t : Run q), φ (point A r) = point B t ↔
        ∃ i, Transport.mapSet f (r.edge i) = t.edge i := by
  obtain ⟨e⟩ := A.order.exists_thresholdIso B.order
    ((A.order.tailCase_empty_iff.mpr c).trans (B.order.tailCase_empty_iff.mpr d).symm)
  obtain ⟨w,hw,zero⟩ := initial c d hp hq e
  have aw : Along φ w.block := by
    rintro _ _ ⟨i,_,_⟩
    exact (Nat.not_lt_zero _ (show i.val < 0 from zero ▸ i.isLt)).elim
  obtain ⟨u⟩ := Exceptional.unused_equiv eq
  obtain ⟨f,_,_,_,path,act⟩ := lift_over φ w hw aw u
  exact ⟨f,path,act⟩

end VCSimpler.FO.Auxiliary.CutLift.Concrete
