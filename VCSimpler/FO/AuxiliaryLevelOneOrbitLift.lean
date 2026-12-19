module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitCut

/-! # Lifting a matched singleton history over a prescribed survivor automorphism -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival
open Survival.StableMatch CutLift CutLift.Concrete Unsigned.System

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} {U V : ℕ → Finset M} {i : ℕ} {x y : M}

def fixed (A : Laws M) : ThresholdIso A.order A.order :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ => rfl⟩

omit [lang.Structure M] [DecidableEq M] in
private theorem reindex {W Z : Finset M} (f : ∀ i, ↥(U i) ≃ ↥(V i))
    (h : W = U i) (g : Z = V i) :
    ∃ e : ↥W ≃ ↥Z, ∀ z : W, ∀ h : z.val ∈ U i, (e z).val = (f i ⟨_,h⟩).val := by
  subst W Z
  exact ⟨f i,fun _ _ => rfl⟩

variable [Countable M] [DecidableEq (Point A p)] {c : A.order.Cofinal} {hp : MarkedPath p}

omit [Countable M] in
/-- The old part of the cut includes the actual level-one vertices.
The stable block at its top controls the induced map on the survivor system. -/
theorem matching_cut (a : Track A p U) (b : Track A p V) (hx : U 0 = {x}) (hy : V 0 = {y})
    (f : ∀ i, ↥(U i) ≃ ↥(V i))
    (m : BlockMatch (system (l := A) c hp) (system (l := A) c hp))
    (r t : Fin m.size → Run p) (hr : ∀ j, point A (r j) = m.left j)
    (ht : ∀ j, point A (t j) = m.right j)
    (tail : ∃ k, ∀ i ≥ k, supportAt (univ.image r) i = U i ∧
      supportAt (univ.image t) i = V i ∧ ∀ j, edges r i j = U i ∧ edges t i j = V i) :
    ∃ C : Cut A A c c hp hp (fixed A), C.view.block = m ∧ C.view.rel x y := by
  obtain ⟨k,tail⟩ := tail
  obtain ⟨j,st⟩ := onMatch c c hp hp m r t hr ht
  let i := max j k
  obtain ⟨lft,rgt,both⟩ := tail i (le_max_right _ _)
  have left := a.cut i lft
  choose g hg using Track.select (A := A) (k := i) (p := p) f
  have send (l) (u : domain A p U i) (h : u.val ∈ U l) :
      g u = (f l ⟨u.val,h⟩).val := (hg u).unique a (.inr ⟨l,⟨_,h⟩,rfl,rfl⟩)
  have last (x) (h : x ∈ supportAt (univ.image r) i) : x ∈ domain A p U i :=
    Track.mem_dom (lft ▸ h) le_rfl
  have ends (u : domain A p U i) (h : u.val ∈ supportAt (univ.image r) i) :
      g u ∈ supportAt (univ.image t) i := by
    rw [lft] at h
    rw [send i u h,rgt]
    exact (f i _).property
  have covers (z) (h : z ∈ supportAt (univ.image t) i) : z ∈ Set.range g := by
    rw [rgt] at h
    obtain ⟨u,eq⟩ := (f i).surjective ⟨z,h⟩
    exact ⟨⟨u.val,Track.mem_dom u.property le_rfl⟩,
      (send i _ u.property).trans (congrArg Subtype.val eq)⟩
  have top := left.path i le_rfl
  obtain ⟨g',mg,old,right⟩ := left.fill (G := univ.image t) A A (fixed A) hp hp
    Set.Subset.rfl left.closed (Pair.diagram_matches a b hg (i+1))
    (fun u h => (hg u).order a h) top
    ((hg ⟨_,top⟩).node a (A.marks.typed _ _ (hp.marked i))).2 last ends covers
  have lu : places r i = U i := (places_eq r i).trans lft
  have rv : places t i = V i := (places_eq t i).trans rgt
  obtain ⟨e,he⟩ := reindex f lu rv
  have carries : Carries (edges r i) (edges t i) e := by
    constructor
    intro l z
    rw [(both l).1,(both l).2,← lu,← rv]
    exact iff_of_true z.property (e z).property
  have agrees (u : domain A p U i) (h : u.val ∈ places r i) :
      g' u = (e ⟨u.val,h⟩).val := by
    have h' : u.val ∈ U i := lu ▸ h
    exact (old u).trans ((send i u h').trans (he ⟨u.val,h⟩ h').symm)
  have stable := fun l (hl : i ≤ l) => st l (le_trans (le_max_left j k) hl)
  let C : Cut A A c c hp hp (fixed A) :=
    ⟨m,r,t,hr,ht,i,domain A p U i,g',left,right,mg,by
      intro l hl
      obtain ⟨P,u,v,_⟩ := stable l hl
      exact ⟨P,u,v⟩,by
      intro l hl
      rw [(tail l (by omega)).1,(tail (l+1) (by omega)).1]
      exact a.step l,by
      intro l hl
      rw [(tail l (by omega)).2.1,(tail (l+1) (by omega)).2.1]
      exact b.step l,e,carries,agrees⟩
  have h : x ∈ U 0 := by rw [hx]; exact mem_singleton_self _
  have eq : (f 0 ⟨x,h⟩).val = y := mem_singleton.mp (hy ▸ (f 0 ⟨x,h⟩).property)
  let z : domain A p U i := ⟨x,Track.mem_dom h (Nat.zero_le _)⟩
  exact ⟨C,rfl,(C.view_rel x y).mpr ⟨z.property,(old z).trans ((send 0 z h).trans eq)⟩⟩

/-- A cut along a survivor automorphism lifts to an automorphism of the model. -/
theorem lift (a : Track A p U) (b : Track A p V) (hx : U 0 = {x}) (hy : V 0 = {y})
    (f : ∀ i, ↥(U i) ≃ ↥(V i))
    (φ : Iso (system (l := A) c hp) (system (l := A) c hp))
    (m : BlockMatch (system (l := A) c hp) (system (l := A) c hp)) (along : Along φ m)
    (r t : Fin m.size → Run p) (hr : ∀ j, point A (r j) = m.left j)
    (ht : ∀ j, point A (t j) = m.right j)
    (tail : ∃ k, ∀ i ≥ k, supportAt (univ.image r) i = U i ∧
      supportAt (univ.image t) i = V i ∧ ∀ j, edges r i j = U i ∧ edges t i j = V i) :
    ∃ e : M ≃[lang] M, e x = y ∧ ∀ r t : Run p, φ (point A r) = point A t ↔
      ∃ i, Transport.mapSet e (r.edge i) = t.edge i := by
  obtain ⟨C,eq,hit⟩ := matching_cut a b hx hy f m r t hr ht tail
  obtain ⟨E,ext,_,_,_,act⟩ := lift_over (e := fixed A) φ C.view ⟨C,rfl⟩
    (eq.symm ▸ along) (Equiv.refl _)
  exact ⟨E,ext x y hit,act⟩

end VCSimpler.FO.Auxiliary.LevelOneOrbit
