module

public import VCSimpler.FO.UnsignedTerminalGraph
public import VCSimpler.FO.ArbitraryCopyMove
public import VCSimpler.FO.AuxiliaryExceptionLimit

/-! # A common cut extension property for isomorphism and ordinal matching -/

@[expose] public section

namespace VCSimpler.FO

namespace Auxiliary.CutLift

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Exceptional
open Unsigned Unsigned.System Unsigned.System.LinearLabels Finset Ordinal
open scoped Classical

variable {M N X Y : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}

/-- The observable data of a cut. Further witnesses for closedness,
path alignment and stabilization can be kept in Strategy.good. -/
structure Match (M N : Type) [lang.Structure M] [lang.Structure N]
    (s : System X) (t : System Y) where
  rel : M → N → Prop
  finite : {x | ∃ y, rel x y}.Finite
  pair : ∀ ⦃x y a b⦄, rel x y → rel a b → (x = a ↔ y = b)
  named : ∀ ⦃x y⦄, rel x y → x ∉ unused M ∧ y ∉ unused N
  atom : ∀ {k} (r : lang.Relations k) (a : Fin k → M) (b : Fin k → N),
    (∀ i, rel (a i) (b i)) → (RelMap r b ↔ RelMap r a)
  block : BlockMatch s t

instance : Preorder (Match M N s t) where
  le p q := ∀ ⦃x y⦄, p.rel x y → q.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ a b _ _ h := b (a h)

/-- One may ask for finitely many points on either side. The chosen
survivor request precedes the choice of its image. The resulting cut can
use a subblock of the supplied extension. -/
structure Strategy (M N : Type) [lang.Structure M] [lang.Structure N]
    (s : System X) (t : System Y) where
  good : Match M N s t → Prop
  start : ∃ p, good p ∧ p.block.size = 0
  forth : ∀ p, good p → ∀ D : Finset M, (∀ x ∈ D, x ∉ unused M) →
    ∃ B : Finset X, ∀ q : BlockMatch s t, p.block ≤ q → B ⊆ univ.map q.left →
      ∃ r, good r ∧ p ≤ r ∧ r.block ≤ q ∧ ∀ x ∈ D, ∃ y, r.rel x y
  back : ∀ p, good p → ∀ D : Finset N, (∀ y ∈ D, y ∉ unused N) →
    ∃ B : Finset Y, ∀ q : BlockMatch s t, p.block ≤ q → B ⊆ univ.map q.right →
      ∃ r, good r ∧ p ≤ r ∧ r.block ≤ q ∧ ∀ y ∈ D, ∃ x, r.rel x y

namespace Match

/-- Build the relational record directly from a map on a finite cut. -/
def ofMap {D : Set M} (fin : D.Finite) (f : D → N) (inj : Function.Injective f)
    (named : ∀ x : D, x.val ∉ unused M ∧ f x ∉ unused N)
    (atom : ∀ {k} (r : lang.Relations k) (a : Fin k → D),
      RelMap r (f ∘ a) ↔ RelMap r (Subtype.val ∘ a))
    (block : BlockMatch s t) : Match M N s t where
  rel x y := ∃ h : x ∈ D, f ⟨x,h⟩ = y
  finite := fin.subset fun _ ⟨_,h,_⟩ => h
  pair := by
    rintro x _ z _ ⟨hx,rfl⟩ ⟨hz,rfl⟩
    exact ⟨fun e => congrArg f (Subtype.ext e),fun e => congrArg Subtype.val (inj e)⟩
  named := by
    rintro x _ ⟨hx,rfl⟩
    exact named ⟨x,hx⟩
  atom := by
    intro k r a b h
    choose mem eq using h
    let u : Fin k → D := fun i => ⟨a i,mem i⟩
    rw [← show f ∘ u = b from funext eq]
    exact atom r u
  block := block

def dom (p : Match M N s t) := {x | ∃ y, p.rel x y}
def ran (p : Match M N s t) := {y | ∃ x, p.rel x y}

/-- The maps in the two directions are inverse on their finite domains. -/
noncomputable def bijection (p : Match M N s t) : p.dom ≃ p.ran where
  toFun x := ⟨x.property.choose,x.val,x.property.choose_spec⟩
  invFun y := ⟨y.property.choose,y.val,y.property.choose_spec⟩
  left_inv x := Subtype.ext ((p.pair
    (show p.rel _ x.property.choose from
      (show ∃ u, p.rel u x.property.choose from ⟨x.val,x.property.choose_spec⟩).choose_spec)
    x.property.choose_spec).mpr rfl)
  right_inv y := Subtype.ext ((p.pair
    (show p.rel y.property.choose _ from
      (show ∃ v, p.rel y.property.choose v from ⟨y.val,y.property.choose_spec⟩).choose_spec)
    y.property.choose_spec).mp rfl)

theorem rel_bijection (p : Match M N s t) (x : p.dom) : p.rel x (p.bijection x) :=
  x.property.choose_spec

theorem ran_finite (p : Match M N s t) : p.ran.Finite := by
  let _ : Finite p.dom := p.finite.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective _ p.bijection.symm.injective)

def flip (p : Match M N s t) : Match N M t s where
  rel y x := p.rel x y
  finite := p.ran_finite
  pair := fun _ _ _ _ a b => (p.pair a b).symm
  named := fun _ _ a => (p.named a).symm
  atom := fun r a b h => (p.atom r b a h).symm
  block := p.block.flip

@[simp] theorem flip_flip (p : Match M N s t) : p.flip.flip = p := rfl

end Match

/-- Restrict an arbitrary covering response to exactly the selected
closed block, retaining every pair of the previous end match. -/
theorem restrictBlock {p q : BlockMatch s t} (le : p ≤ q) {B : Finset X}
    (cl : s.data.part B) (old : univ.map p.left ⊆ B) (sub : B ⊆ univ.map q.left) :
    ∃ r, p ≤ r ∧ r ≤ q ∧ univ.map r.left = B := by
  obtain ⟨f,hf⟩ := exists_enum B
  rw [← hf] at cl old sub
  obtain ⟨u,e⟩ := Atlas.factor sub
  have ev (i) : q.left (u i) = f i := DFunLike.congr_fun e i
  let r : BlockMatch s t :=
    ⟨_,f,u.trans q.right,cl,
      fun C => by rw [← e,← map_map,← map_map]; exact q.part _,
      fun C => by rw [← e,← map_map,← map_map]; exact q.grade _,
      fun C i => by rw [← e,← map_map,← map_map]; exact q.row _ _⟩
  refine ⟨r,?_,?_,hf⟩
  · intro x y h
    have mem : x ∈ univ.map p.left := by
      obtain ⟨i,hi,_⟩ := h
      exact mem_map.mpr ⟨i,mem_univ _,hi⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp (old mem)
    have hx := (ev i).trans hi
    exact ⟨i,hi,(BlockMatch.pairs (show q.rel x (q.right (u i)) from
      ⟨u i,hx,rfl⟩) (le h)).mp rfl⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨u i,ev i,rfl⟩

/-- The one-sided, exact version of the manuscript extension lemma. -/
def ClosedForth (good : Match M N s t → Prop) : Prop :=
  ∀ p, good p → ∀ D : Finset M, (∀ x ∈ D, x ∉ unused M) →
    ∃ B : Finset X, s.data.part B ∧ univ.map p.block.left ⊆ B ∧
      ∀ q : BlockMatch s t, p.block ≤ q → univ.map q.left = B →
        ∃ r, good r ∧ p ≤ r ∧ r.block ≤ q ∧ ∀ x ∈ D, ∃ y, r.rel x y

theorem ClosedForth.cover {good : Match M N s t → Prop} (h : ClosedForth good)
    (p : Match M N s t) (hp : good p) (D : Finset M) (hd : ∀ x ∈ D, x ∉ unused M) :
    ∃ B : Finset X, ∀ q : BlockMatch s t, p.block ≤ q → B ⊆ univ.map q.left →
      ∃ r, good r ∧ p ≤ r ∧ r.block ≤ q ∧ ∀ x ∈ D, ∃ y, r.rel x y := by
  obtain ⟨B,cl,old,go⟩ := h p hp D hd
  refine ⟨B,?_⟩
  intro q le sub
  obtain ⟨a,pa,aq,eq⟩ := restrictBlock le cl old sub
  obtain ⟨r,hr,pr,ra,hit⟩ := go a pa eq
  exact ⟨r,hr,pr,ra.trans aq,hit⟩

/-- It suffices to prove the same closed extension lemma twice with
the two models interchanged. -/
def Strategy.ofClosed {good : Match M N s t → Prop} {rev : Match N M t s → Prop}
    (init : ∃ p, good p ∧ p.block.size = 0)
    (symm : ∀ p, good p ↔ rev p.flip) (f : ClosedForth good) (b : ClosedForth rev) :
    Strategy M N s t where
  good := good
  start := init
  forth := f.cover
  back := by
    intro p hp D hd
    obtain ⟨B,go⟩ := b.cover p.flip ((symm p).mp hp) D hd
    refine ⟨B,?_⟩
    intro q le sub
    obtain ⟨r,hr,pr,rq,hit⟩ := go q.flip (BlockMatch.flip_mono le) sub
    exact ⟨r.flip,(symm r.flip).mpr hr,fun _ _ a => pr a,BlockMatch.flip_mono rq,hit⟩

/-- The sole cut hypothesis used in both applications. -/
def Extension : Prop :=
  ∀ {M N : Type} [Countable M] [Countable N] [lang.Structure M] [lang.Structure N]
    (A : Laws M) (B : Laws N) (c : A.order.Cofinal) (d : B.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} (hp : MarkedPath p) (hq : MarkedPath q),
    Nonempty (Strategy M N (Survival.system (l := A) c hp) (Survival.system (l := B) d hq))

def Along (e : System.Iso s t) (p : BlockMatch s t) : Prop :=
  ∀ ⦃x y⦄, p.rel x y → e x = y

theorem Along.enlarge {e : System.Iso s t} {p : BlockMatch s t} (a : Along e p)
    (U : Finset X) (V : Finset Y) :
    ∃ q, Along e q ∧ p ≤ q ∧ U ⊆ univ.map q.left ∧ V ⊆ univ.map q.right := by
  obtain ⟨C,hC,sub⟩ := s.cover (univ.map p.left ∪ (U ∪ V.map e.toEquiv.symm.toEmbedding))
  obtain ⟨f,eq⟩ := exists_enum C
  rw [← eq] at hC sub
  obtain ⟨old,uv⟩ := union_subset_iff.mp sub
  obtain ⟨u,v⟩ := union_subset_iff.mp uv
  let g := f.trans e.toEquiv.toEmbedding
  let q : BlockMatch s t := ⟨_,f,g,hC,fun B => by rw [← map_map]; exact e.part _,
    fun B => by rw [← map_map]; exact e.grade _,
    fun B i => by rw [← map_map]; exact e.row _ _⟩
  refine ⟨q,?_,?_,u,?_⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    rfl
  · intro x y h
    have hx : x ∈ univ.map p.left := by
      obtain ⟨j,hj,_⟩ := h
      exact mem_map.mpr ⟨j,mem_univ _,hj⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp (old hx)
    exact ⟨i,hi,(congrArg e.toEquiv hi).trans (a h)⟩
  · intro y hy
    obtain ⟨i,_,hi⟩ := mem_map.mp (v (mem_map_of_mem _ hy))
    exact mem_map.mpr ⟨i,mem_univ _,(congrArg e.toEquiv hi).trans (e.toEquiv.apply_symm_apply y)⟩

theorem Strategy.lift [Countable M] [Countable N] (h : Strategy M N s t)
    (A : Laws M) (B : Laws N) (e : System.Iso s t) (d : ↥(unused M) ≃ ↥(unused N)) :
    ∃ f : M ≃[lang] N, ∀ x : unused M, f x = (d x).val := by
  let P := {p : Match M N s t // h.good p ∧ Along e p.block}
  let R (p : P) := p.val.rel
  have moves : Moves M N P R := by
    refine ⟨fun _ _ le _ _ xy => le xy,fun p => p.val.pair,fun p => p.val.named,
      fun p => p.val.atom,?_,?_⟩
    · intro p x hx
      obtain ⟨U,go⟩ := h.forth _ p.property.1 {x} (by simpa using hx)
      obtain ⟨q,aq,le,sub,_⟩ := p.property.2.enlarge U ∅
      obtain ⟨r,hr,pr,rq,hit⟩ := go q le sub
      exact ⟨⟨r,hr,fun _ _ xy => aq (rq xy)⟩,hit x (mem_singleton_self _),pr⟩
    · intro p y hy
      obtain ⟨V,go⟩ := h.back _ p.property.1 {y} (by simpa using hy)
      obtain ⟨q,aq,le,_,sub⟩ := p.property.2.enlarge ∅ V
      obtain ⟨r,hr,pr,rq,hit⟩ := go q le sub
      exact ⟨⟨r,hr,fun _ _ xy => aq (rq xy)⟩,hit y (mem_singleton_self _),pr⟩
  obtain ⟨p,hp,zero⟩ := h.start
  have a : Along e p.block := by
    rintro _ _ ⟨i,_,_⟩
    exact (Nat.not_lt_zero _ (show i.val < 0 from zero ▸ i.isLt)).elim
  obtain ⟨f,_,free⟩ := moves.extend A B ⟨p,hp,a⟩ d
  exact ⟨f,free⟩

theorem Extension.lifts (ext : Extension) : Terminal.Lifts := by
  intro M N _ _ _ _ A B c d p q hp hq eq iso
  obtain ⟨h⟩ := ext A B c d hp hq
  obtain ⟨e⟩ := iso
  obtain ⟨u⟩ := unused_equiv eq
  obtain ⟨f,_⟩ := h.lift A B e u
  exact ⟨f⟩

/-- Add all unused pairs at once, independently of the finite cut. -/
def Match.full (p : Match M N s t) (d : ↥(unused M) ≃ ↥(unused N)) (x : M) (y : N) :=
  p.rel x y ∨ ∃ u : unused M, u.val = x ∧ (d u).val = y

variable {p q : Match M N s t} {d : ↥(unused M) ≃ ↥(unused N)}

theorem Match.full_mono (le : p ≤ q) : p.full d ≤ q.full d :=
  fun _ _ xy => Or.imp_left (fun h => le h) xy

theorem Match.full_pair {x a : M} {y b : N} (u : p.full d x y) (v : p.full d a b) :
    x = a ↔ y = b := by
  rcases u with u | ⟨i,rfl,rfl⟩ <;> rcases v with v | ⟨j,rfl,rfl⟩
  · exact p.pair u v
  · exact iff_of_false (fun e => (p.named u).1 (e.symm ▸ j.property))
      (fun e => (p.named u).2 (e.symm ▸ (d j).property))
  · exact iff_of_false (fun e => (p.named v).1 (e ▸ i.property))
      (fun e => (p.named v).2 (e ▸ (d i).property))
  · exact Subtype.ext_iff.symm.trans (d.injective.eq_iff.symm.trans Subtype.ext_iff)

theorem Match.full_atom (A : Laws M) (B : Laws N) {k} (r : lang.Relations k)
    (a : Fin k → M) (b : Fin k → N) (h : ∀ i, p.full d (a i) (b i)) :
    RelMap r b ↔ RelMap r a := by
  by_cases old : ∀ i, p.rel (a i) (b i)
  · exact p.atom _ _ _ old
  push Not at old
  obtain ⟨i,hi⟩ := old
  obtain ⟨u,hu,du⟩ := (h i).resolve_left hi
  have x : a i ∈ unused M := hu ▸ u.property
  have y : b i ∈ unused N := du ▸ (d u).property
  exact iff_of_false
    (fun z => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel B r le_rfl _ z i⟩ y)
    (fun z => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel A r le_rfl _ z i⟩ x)

def Ready (h : Strategy M N s t) (ξ : Ordinal.{0}) (p : Match M N s t) :=
  h.good p ∧ BlockMatch.Agrees (Copy.marks s ξ) (Copy.marks t ξ) p.block

variable {h : Strategy M N s t} {ξ η : Ordinal.{0}}

theorem Ready.restrict (a : Ready h η p) (le : ξ ≤ η) : Ready h ξ p :=
  ⟨a.1,Copy.restrict_marks le a.2⟩

theorem Strategy.initial (h : Strategy M N s t) (ξ : Ordinal.{0}) : ∃ p, Ready h ξ p := by
  obtain ⟨p,hp,zero⟩ := h.start
  exact ⟨p,hp,fun i => (Nat.not_lt_zero _ (show i.val < 0 from zero ▸ i.isLt)).elim⟩

variable {α β : Ordinal.{0}}

theorem Ready.forth_of_height (a : Ready h (ξ+1) p) (left : s.IsHeight α) (right : t.IsHeight β)
    (hs : ξ < α) (ht : ξ < β)
    (d : ↥(unused M) ≃ ↥(unused N)) (x : M) :
    ∃ q, Ready h ξ q ∧ p ≤ q ∧ ∃ y, q.full d x y := by
  by_cases hx : x ∈ unused M
  · exact ⟨p,a.restrict (lt_add_one _).le,le_rfl,_,Or.inr ⟨⟨x,hx⟩,rfl,rfl⟩⟩
  obtain ⟨U,go⟩ := h.forth p a.1 {x} (by simpa using hx)
  obtain ⟨q,aq,le,sub⟩ := Copy.forth_of_isHeight left right hs ht (lt_add_one _) a.2 U
  obtain ⟨r,hr,pr,rq,hit⟩ := go q le sub
  obtain ⟨y,hy⟩ := hit _ (mem_singleton_self _)
  exact ⟨r,⟨hr,fun i => aq.apply (rq ⟨i,rfl,rfl⟩)⟩,pr,y,Or.inl hy⟩

theorem Ready.back_of_height (a : Ready h (ξ+1) p) (left : s.IsHeight α) (right : t.IsHeight β)
    (hs : ξ < α) (ht : ξ < β)
    (d : ↥(unused M) ≃ ↥(unused N)) (y : N) :
    ∃ q, Ready h ξ q ∧ p ≤ q ∧ ∃ x, q.full d x y := by
  by_cases hy : y ∈ unused N
  · let v : unused N := ⟨y,hy⟩
    exact ⟨p,a.restrict (lt_add_one _).le,le_rfl,_,Or.inr
      ⟨d.symm v,rfl,congrArg Subtype.val (d.apply_symm_apply v)⟩⟩
  obtain ⟨U,go⟩ := h.back p a.1 {y} (by simpa using hy)
  obtain ⟨q,aq,le,sub⟩ := Copy.back_of_isHeight left right hs ht (lt_add_one _) a.2 U
  obtain ⟨r,hr,pr,rq,hit⟩ := go q le sub
  obtain ⟨x,hx⟩ := hit _ (mem_singleton_self _)
  exact ⟨r,⟨hr,fun i => aq.apply (rq ⟨i,rfl,rfl⟩)⟩,pr,x,Or.inl hx⟩

variable [Countable X] [Countable Y]

theorem Ready.forth (a : Ready h (ξ+1) p) (hs : ξ < s.height) (ht : ξ < t.height)
    (d : ↥(unused M) ≃ ↥(unused N)) (x : M) :
    ∃ q, Ready h ξ q ∧ p ≤ q ∧ ∃ y, q.full d x y :=
  a.forth_of_height s.height_spec t.height_spec hs ht d x

theorem Ready.back (a : Ready h (ξ+1) p) (hs : ξ < s.height) (ht : ξ < t.height)
    (d : ↥(unused M) ≃ ↥(unused N)) (y : N) :
    ∃ q, Ready h ξ q ∧ p ≤ q ∧ ∃ x, q.full d x y :=
  a.back_of_height s.height_spec t.height_spec hs ht d y

end Auxiliary.CutLift

end VCSimpler.FO
