module

public import VCSimpler.FO.AuxiliaryCutLift
public import VCSimpler.FO.ArbitraryCopyRow

/-! # Back-and-forth on cuts without a countability assumption

Keep the cut's end inside a block belonging to the given back-and-forth
family. The unused centers have their own finite partial bijection, since
their two infinite cardinalities may be different.
-/

@[expose] public section

namespace VCSimpler.FO.WidePotential

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open Auxiliary Auxiliary.Exceptional Auxiliary.CutLift Unsigned Unsigned.System
open scoped Classical ENat

variable {X Y M N : Type} [DecidableEq X] [DecidableEq Y]
  {s : System X} {t : System Y} [lang.Structure M] [lang.Structure N]

/-- A nonempty family of finite block matches with one-point moves. -/
def BlockBF (s : System X) (t : System Y) : Prop :=
  ∃ P : BlockMatch s t → Prop, (∃ p, P p) ∧ BlockMatch.Forth P ∧ BlockMatch.Back P

theorem BlockBF.of_iso (e : System.Iso s t) : BlockBF s t := by
  refine ⟨Along e,⟨BlockMatch.empty s t,?_⟩,?_,?_⟩
  · rintro _ _ ⟨i,_,_⟩
    exact Fin.elim0 i
  · intro p hp x
    obtain ⟨q,hq,le,hit,_⟩ := hp.enlarge {x} ∅
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hit (mem_singleton_self _))
    exact ⟨q,hq,le,_,i,rfl,rfl⟩
  · intro p hp y
    obtain ⟨q,hq,le,_,hit⟩ := hp.enlarge ∅ {y}
    obtain ⟨i,_,rfl⟩ := mem_map.mp (hit (mem_singleton_self _))
    exact ⟨q,hq,le,_,i,rfl,rfl⟩

/-- In particular the terminal comparison works at arbitrary carrier sizes. -/
theorem BlockBF.of_grade_low [Infinite X] [Infinite Y] {α : Ordinal.{0}}
    (hs : s.IsHeight α) (ht : t.IsHeight α)
    (grade : s.K (s.remaining α) = t.K (t.remaining α))
    (low : (∃ x ∈ s.remaining α, s.b (s.remaining α) x < s.K (s.remaining α)) ↔
      ∃ y ∈ t.remaining α, t.b (t.remaining α) y < t.K (t.remaining α)) :
    BlockBF s t :=
  ⟨Terminal.Compatible α,⟨BlockMatch.empty s t,
    Terminal.compatible_of_row hs ht grade low (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)⟩,
    Terminal.compatible_backAndForth hs ht⟩

variable {P : BlockMatch s t → Prop}

theorem forth_finset (forth : BlockMatch.Forth P) {p} (hp : P p) (U : Finset X) :
    ∃ q, P q ∧ p ≤ q ∧ U ⊆ univ.map q.left := by
  induction U using Finset.induction_on with
  | empty => exact ⟨p,hp,le_rfl,empty_subset _⟩
  | @insert x U _ ih =>
    obtain ⟨q,hq,pq,sub⟩ := ih
    obtain ⟨r,hr,qr,_,i,eq,_⟩ := forth q hq x
    exact ⟨r,hr,pq.trans qr,insert_subset (mem_map.mpr ⟨i,mem_univ _,eq⟩)
      (sub.trans (BlockMatch.leftBlock_mono qr))⟩

theorem back_finset (back : BlockMatch.Back P) {p} (hp : P p) (V : Finset Y) :
    ∃ q, P q ∧ p ≤ q ∧ V ⊆ univ.map q.right := by
  induction V using Finset.induction_on with
  | empty => exact ⟨p,hp,le_rfl,empty_subset _⟩
  | @insert y V _ ih =>
    obtain ⟨q,hq,pq,sub⟩ := ih
    obtain ⟨r,hr,qr,_,i,_,eq⟩ := back q hq y
    exact ⟨r,hr,pq.trans qr,insert_subset (mem_map.mpr ⟨i,mem_univ _,eq⟩)
      (sub.trans (BlockMatch.leftBlock_mono (BlockMatch.flip_mono qr)))⟩

/-- The positions need not belong to a downward closed family. Only a
witness extending the visible block of each cut is retained. -/
theorem named_moves (h : Strategy M N s t) (bf : BlockBF s t) :
    ∃ Q : Match M N s t → Prop, (∃ p, Q p) ∧
      Moves M N {p // Q p} (fun p => p.val.rel) := by
  obtain ⟨R,⟨m,hm⟩,forth,back⟩ := bf
  let Q := fun p => h.good p ∧ ∃ q, p.block ≤ q ∧ R q
  obtain ⟨p,hp,zero⟩ := h.start
  refine ⟨Q,⟨p,hp,m,?_,hm⟩,fun _ _ le _ _ xy => le xy,fun a => a.val.pair,
    fun a => a.val.named,fun a => a.val.atom,?_,?_⟩
  · rintro _ _ ⟨i,_,_⟩
    exact (Nat.not_lt_zero _ (show i.val < 0 from zero ▸ i.isLt)).elim
  · rintro ⟨a,ha,b,ab,hb⟩ x hx
    obtain ⟨U,go⟩ := h.forth a ha {x} (by simpa using hx)
    obtain ⟨q,hq,bq,hit⟩ := forth_finset forth hb U
    obtain ⟨r,hr,ar,rq,out⟩ := go q (ab.trans bq) hit
    exact ⟨⟨r,hr,q,rq,hq⟩,out _ (mem_singleton_self _),ar⟩
  · rintro ⟨a,ha,b,ab,hb⟩ y hy
    obtain ⟨V,go⟩ := h.back a ha {y} (by simpa using hy)
    obtain ⟨q,hq,bq,hit⟩ := back_finset back hb V
    obtain ⟨r,hr,ar,rq,out⟩ := go q (ab.trans bq) hit
    exact ⟨⟨r,hr,q,rq,hq⟩,out _ (mem_singleton_self _),ar⟩

/-- A partial bijection on the unused sorts, with the finite cardinal
invariant needed to find a fresh partner. -/
structure Free (M N : Type) [lang.Structure M] [lang.Structure N] where
  rel : M → N → Prop
  mem : ∀ ⦃x y⦄, rel x y → x ∈ unused M ∧ y ∈ unused N
  pair : ∀ ⦃x y z w⦄, rel x y → rel z w → (x = z ↔ y = w)
  left : {x | ∃ y, rel x y}.Finite
  right : {y | ∃ x, rel x y}.Finite
  balance : {x | ∃ y, rel x y}.encard = {y | ∃ x, rel x y}.encard

namespace Free

def empty (M N : Type) [lang.Structure M] [lang.Structure N] : Free M N :=
  ⟨fun _ _ => False,fun _ _ h => h.elim,fun _ _ _ _ h => h.elim,by simp,by simp,by simp⟩

def flip (u : Free M N) : Free N M :=
  ⟨Function.swap u.rel,fun _ _ h => (u.mem h).symm,fun _ _ _ _ h k => (u.pair h k).symm,
    u.right,u.left,u.balance.symm⟩

theorem forth (u : Free M N) (eq : (unused M).encard = (unused N).encard)
    (x : M) (hx : x ∈ unused M) : ∃ v : Free M N, u.rel ≤ v.rel ∧ ∃ y, v.rel x y := by
  let D := {a | ∃ b, u.rel a b}
  let E := {b | ∃ a, u.rel a b}
  by_cases old : x ∈ D
  · exact ⟨u,le_rfl,old⟩
  have lt : D.encard < (unused M).encard := u.left.encard_lt_encard
    ⟨fun _ h => (u.mem h.choose_spec).1,fun sub => old (sub hx)⟩
  have bal : D.encard = E.encard := u.balance
  rw [bal,eq] at lt
  obtain ⟨y,hy,fresh⟩ : ∃ y ∈ unused N, y ∉ E :=
    Set.not_subset.mp (fun sub => lt.not_ge (Set.encard_mono sub))
  let r := fun a b => (a = x ∧ b = y) ∨ u.rel a b
  have dom : {a | ∃ b, r a b} = insert x D := by ext; simp [r,D,exists_or]
  have ran : {b | ∃ a, r a b} = insert y E := by ext; simp [r,E,exists_or]
  refine ⟨⟨r,?_,?_,by rw [dom]; exact u.left.insert _,by rw [ran]; exact u.right.insert _,?_⟩,
    fun _ _ h => Or.inr h,y,Or.inl ⟨rfl,rfl⟩⟩
  · rintro _ _ (⟨rfl,rfl⟩ | h)
    · exact ⟨hx,hy⟩
    · exact u.mem h
  · rintro a b c d (⟨rfl,rfl⟩ | h) (⟨rfl,rfl⟩ | k)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (fun e => old ⟨_,e.symm ▸ k⟩) (fun e => fresh ⟨_,e.symm ▸ k⟩)
    · exact iff_of_false (fun e => old ⟨_,e ▸ h⟩) (fun e => fresh ⟨_,e ▸ h⟩)
    · exact u.pair h k
  · rw [dom,ran,Set.encard_insert_of_notMem old,Set.encard_insert_of_notMem fresh]
    exact congrArg (· + 1) u.balance

theorem back (u : Free M N) (eq : (unused M).encard = (unused N).encard)
    (y : N) (hy : y ∈ unused N) : ∃ v : Free M N, u.rel ≤ v.rel ∧ ∃ x, v.rel x y := by
  obtain ⟨v,le,x,h⟩ := u.flip.forth eq.symm y hy
  exact ⟨v.flip,fun a b => le b a,x,h⟩

end Free

/-- A back-and-forth family of partial maps of the centers, including
the unused elements. Atomic tests have the orientation of CutLift.Match. -/
structure Centers (M N : Type) [lang.Structure M] [lang.Structure N] where
  good : (M → N → Prop) → Prop
  start : ∃ R, good R
  pair : ∀ {R}, good R → ∀ ⦃x y z w⦄, R x y → R z w → (x = z ↔ y = w)
  atom : ∀ {R}, good R → ∀ {k} (r : lang.Relations k) (a : Fin k → M) (b : Fin k → N),
    (∀ i, R (a i) (b i)) → (RelMap r b ↔ RelMap r a)
  forth : ∀ {R}, good R → ∀ x, ∃ S, good S ∧ R ≤ S ∧ ∃ y, S x y
  back : ∀ {R}, good R → ∀ y, ∃ S, good S ∧ R ≤ S ∧ ∃ x, S x y

theorem centers (A : Laws M) (B : Laws N) (h : Strategy M N s t) (bf : BlockBF s t)
    (eq : (unused M).encard = (unused N).encard) : Nonempty (Centers M N) := by
  obtain ⟨Q,⟨p,hp⟩,moves⟩ := named_moves h bf
  let R (a : {p // Q p}) (u : Free M N) (x : M) (y : N) := a.val.rel x y ∨ u.rel x y
  refine ⟨⟨fun S => ∃ a u, S = R a u,⟨_,⟨p,hp⟩,Free.empty M N,rfl⟩,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨a,u,rfl⟩ x y z w (h₁ | h₁) (h₂ | h₂)
    · exact a.val.pair h₁ h₂
    · exact iff_of_false (fun e => (a.val.named h₁).1 (e.symm ▸ (u.mem h₂).1))
        (fun e => (a.val.named h₁).2 (e.symm ▸ (u.mem h₂).2))
    · exact iff_of_false (fun e => (a.val.named h₂).1 (e ▸ (u.mem h₁).1))
        (fun e => (a.val.named h₂).2 (e ▸ (u.mem h₁).2))
    · exact u.pair h₁ h₂
  · rintro _ ⟨a,u,rfl⟩ k r f g rel
    by_cases old : ∀ i, a.val.rel (f i) (g i)
    · exact a.val.atom _ _ _ old
    obtain ⟨i,hi⟩ := not_forall.mp old
    have free := u.mem ((rel i).resolve_left hi)
    exact iff_of_false
      (fun z => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel B r le_rfl _ z i⟩ free.2)
      (fun z => (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel A r le_rfl _ z i⟩ free.1)
  · rintro _ ⟨a,u,rfl⟩ x
    by_cases hx : x ∈ unused M
    · obtain ⟨v,le,y,hit⟩ := u.forth eq x hx
      exact ⟨_,⟨a,v,rfl⟩,fun i j => Or.imp_right (le i j),y,.inr hit⟩
    · obtain ⟨b,⟨y,hit⟩,le⟩ := moves.forth a x hx
      exact ⟨_,⟨b,u,rfl⟩,fun _ _ => Or.imp_left (fun h => moves.mono le h),y,.inl hit⟩
  · rintro _ ⟨a,u,rfl⟩ y
    by_cases hy : y ∈ unused N
    · obtain ⟨v,le,x,hit⟩ := u.back eq y hy
      exact ⟨_,⟨a,v,rfl⟩,fun i j => Or.imp_right (le i j),x,.inr hit⟩
    · obtain ⟨b,⟨x,hit⟩,le⟩ := moves.back a y hy
      exact ⟨_,⟨b,u,rfl⟩,fun _ _ => Or.imp_left (fun h => moves.mono le h),x,.inl hit⟩

end VCSimpler.FO.WidePotential
