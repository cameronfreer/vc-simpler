module

public import VCSimpler.FO.InitialCutLocality
public import TauCeti.ModelTheory.BackAndForth.Equivalence

/-! # The finite-depth game in the full auxiliary language

For every level l we keep a match containing the played pairs in the
interval of radius r about l. Different intervals need only agree on the
played pairs, the prescribed order and the unused elements. A move at i
uses the match about i for every smaller interval meeting i. Halving the
radius ensures that this match covers those intervals in their entirety.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
open TauCeti Ordinal Exceptional

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {A : Laws M} {B : Laws N} {e : ThresholdIso A.order B.order}
  {u : ↥(unused M) ≃ ↥(unused N)} {h n l r : ℕ}
  {a : Fin n → M} {b : Fin n → N}

namespace InitialCut

namespace Level

def full (w : Level A B e h) (u : ↥(unused M) ≃ ↥(unused N)) (x : M) (y : N) :=
  w.Rel x y ∨ ∃ z : unused M, z.val = x ∧ (u z).val = y

variable {w v : Level A B e h} {x x' : M} {y y' : N}

theorem full_flip (p : w.full u x y) : w.flip.full u.symm y x := by
  rcases p with ⟨i,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
  · exact .inl ⟨i,rfl,rfl⟩
  · exact .inr ⟨u z,rfl,congrArg Subtype.val (u.symm_apply_apply z)⟩

theorem full_mono (le : w.toMatch ≤ v.toMatch) (p : w.full u x y) : v.full u x y :=
  p.imp_left (fun a => le a)

private theorem named (p : w.Rel x y) : x ∉ unused M ∧ y ∉ unused N := by
  obtain ⟨j,rfl,rfl⟩ := p
  exact ⟨(named_iff _).mpr ⟨_,w.ka j⟩,(named_iff _).mpr ⟨_,w.kb j⟩⟩

theorem full_pair (p : w.full u x y) (q : w.full u x' y') : x = x' ↔ y = y' := by
  rcases p with p | ⟨i,rfl,rfl⟩ <;> rcases q with q | ⟨j,rfl,rfl⟩
  · exact w.pair p q
  · exact iff_of_false (fun eq => (named p).1 (eq.symm ▸ j.property))
      (fun eq => (named p).2 (eq.symm ▸ (u j).property))
  · exact iff_of_false (fun eq => (named q).1 (eq ▸ i.property))
      (fun eq => (named q).2 (eq ▸ (u i).property))
  · exact Subtype.ext_iff.symm.trans (u.injective.eq_iff.symm.trans Subtype.ext_iff)

theorem at_right {j : ℕ} (p : w.Rel x y) (a : At j x) (lt : j < h) : At j y := by
  obtain ⟨i,rfl,rfl⟩ := p
  rcases a with n|v
  · have t := (Restriction.node_iff h w.a j i).mpr ⟨lt,n⟩
    rw [w.same] at t
    exact .inl ((Restriction.node_iff _ _ _ _).mp t).2
  · have t := (Restriction.vertex_iff h w.a j i).mpr ⟨lt,v⟩
    rw [w.same] at t
    exact .inr ((Restriction.vertex_iff _ _ _ _).mp t).2

end Level

/-- The two tuples can be matched locally around *each* level. Either
coordinate in the interval suffices to require the pair. -/
def Windows (A : Laws M) (B : Laws N) (e : ThresholdIso A.order B.order)
    (u : ↥(unused M) ≃ ↥(unused N)) (r : ℕ) (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ l, ∃ h, l+r < h ∧ ∃ w : Level A B e h,
    ∀ i, Band l r (a i) ∨ Band l r (b i) → w.full u (a i) (b i)

namespace Windows

theorem flip (p : Windows A B e u r a b) : Windows B A e.symm u.symm r b a := by
  intro l
  obtain ⟨h,lt,w,hw⟩ := p l
  exact ⟨h,lt,w.flip,fun i o => Level.full_flip (hw i o.symm)⟩

theorem mono {s : ℕ} (p : Windows A B e u r a b) (le : s ≤ r) : Windows A B e u s a b := by
  intro l
  obtain ⟨h,lt,w,hw⟩ := p l
  have sub {X : Type} [lang.Structure X] {x : X} (v : Band l s x) : Band l r x := by
    intro i t
    have := v i t
    omega
  exact ⟨h,by omega,w,fun i o => hw i (o.imp sub sub)⟩

private theorem eq (p : Windows A B e u r a b) {i j} (ha : a i = a j) : b i = b j := by
  obtain ⟨l,hi⟩ := band_some A (a i) r
  obtain ⟨_,_,_,hw⟩ := p l
  exact (Level.full_pair (hw i (.inl hi)) (hw j (.inl (ha ▸ hi)))).mp ha

private theorem rel (p : Windows A B e u 2 a b) {k : ℕ}
    (s : lang.Relations k) (f : Fin k → Fin n) (t : RelMap s (a ∘ f)) :
    RelMap s (b ∘ f) := by
  obtain ⟨h,lt,w,hw⟩ := p s.val.1
  have hit (j : Fin k) : w.Rel (a (f j)) (b (f j)) := by
    refine (hw (f j) (.inl (band_of_rel A s _ t j))).resolve_right ?_
    rintro ⟨z,hz,_⟩
    exact (named_iff _).mpr ⟨_,FiniteIso.retained_of_rel A s le_rfl _ t j⟩
      (show a (f j) ∈ unused M from hz ▸ z.property)
  unfold FiniteIso.Match.Rel at hit
  choose g hg kg using hit
  have test := w.toMatch.atom A B ⟨k,s⟩ (show s.val.1 ≤ h by omega) g
  change RelMap s (w.b ∘ g) ↔ RelMap s (w.a ∘ g) at test
  rw [show w.b ∘ g = b ∘ f from funext kg, show w.a ∘ g = a ∘ f from funext hg] at test
  exact test.mpr t

theorem atomic (p : Windows A B e u 2 a b) : SameAtomicType (L := lang) a b := by
  rw [sameAtomicType_iff]
  exact ⟨fun _ _ => ⟨p.eq,p.flip.eq⟩, fun s f => ⟨p.rel s f,p.flip.rel s f⟩⟩

private theorem snoc {x : M} {y : N} {w : Level A B e h}
    (old : ∀ i, Band l r (a i) ∨ Band l r (b i) → w.full u (a i) (b i))
    (new : Band l r x ∨ Band l r y → w.full u x y) :
    ∀ i, Band l r (Fin.snoc (α := fun _ => M) a x i) ∨
      Band l r (Fin.snoc (α := fun _ => N) b y i) →
      w.full u (Fin.snoc (α := fun _ => M) a x i) (Fin.snoc (α := fun _ => N) b y i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using new
  | cast j => simpa using old j

/-- A move at one level can be answered uniformly on all smaller intervals
that see the new coordinate. -/
private theorem move_at (p : Windows A B e u (r+r) a b) {x : M} {j : ℕ} (atx : At j x) :
    ∃ y, Windows A B e u r (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨h,lt,w,hw⟩ := p j
  obtain ⟨v,le,y,xy⟩ := w.forth (by omega) x (atx.retained (by omega))
  have aty := Level.at_right xy atx (by omega)
  refine ⟨y,fun l => ?_⟩
  by_cases near : l ≤ j+r ∧ j ≤ l+r
  · have sub {X : Type} [lang.Structure X] {z : X} (o : Band l r z) : Band j (r+r) z := by
      intro i hi
      have := o i hi
      omega
    exact ⟨h,by omega,v,snoc (fun i o => Level.full_mono le (hw i (o.imp sub sub)))
      (fun _ => .inl xy)⟩
  · obtain ⟨k,hk,t,ht⟩ := p.mono (Nat.le_add_right r r) l
    exact ⟨k,hk,t,snoc ht (fun o => (near (o.elim (fun b => b j atx) (fun b => b j aty))).elim)⟩

theorem forth (p : Windows A B e u (r+r) a b) (x : M) :
    ∃ y, Windows A B e u r (Fin.snoc a x) (Fin.snoc b y) := by
  have small := p.mono (Nat.le_add_right r r)
  by_cases ux : x ∈ unused M
  · refine ⟨(u ⟨x,ux⟩).val,fun l => ?_⟩
    obtain ⟨h,lt,w,hw⟩ := small l
    exact ⟨h,lt,w,snoc hw (fun _ => .inr ⟨⟨x,ux⟩,rfl,rfl⟩)⟩
  obtain ⟨_,o|⟨j,_,v⟩|⟨j,_,v⟩⟩ := (named_iff _).mp ux
  · refine ⟨(e.toEquiv ⟨x,o⟩).val,fun l => ?_⟩
    obtain ⟨h,lt,w,hw⟩ := small l
    obtain ⟨v,le,_,i,hx,_⟩ := w.forth (by omega) x (.inl o)
    have eq : v.b i = (e.toEquiv ⟨x,o⟩).val := by
      subst x
      exact v.orders i o
    exact ⟨h,lt,v,snoc (fun i o => Level.full_mono le (hw i o))
      (fun _ => .inl ⟨i,hx,eq⟩)⟩
  · exact p.move_at (j := j) (.inl v)
  · exact p.move_at (j := j) (.inr v)

/-- Radius 2 at depth zero, doubled for each additional move. -/
theorem bf (d : ℕ) (p : Windows A B e u (2^d * 2) a b) :
    BFEquiv (L := lang) (d : Ordinal.{0}) n a b := by
  induction d generalizing n with
  | zero =>
    rw [Nat.cast_zero,BFEquiv.zero]
    exact p.atomic
  | succ d ih =>
    rw [Nat.cast_succ,BFEquiv.add_one]
    rw [show 2^(d+1) * 2 = 2^d * 2 + 2^d * 2 by rw [pow_succ]; omega] at p
    refine ⟨ih (p.mono (Nat.le_add_right _ _)),?_,?_⟩
    · intro x
      obtain ⟨y,q⟩ := p.forth x
      exact ⟨y,ih q⟩
    · intro y
      obtain ⟨x,q⟩ := p.flip.forth y
      exact ⟨x,ih q.flip⟩

end Windows
end InitialCut

/-- Even in the infinite auxiliary language a finite closed match over
the threshold order with matching cut values yields agreement at ω. -/
theorem Exceptional.Match.bf_omega {P : Set M} {f : P → N} (m : Match A B e h P f)
    (fin : P.Finite) (keep : ∀ x ∈ P, Retained (h+1) x)
    (u : ↥(unused M) ≃ ↥(unused N))
    (pairs : ∀ i, (∃ hx : a i ∈ P, f ⟨a i,hx⟩ = b i) ∨
      ∃ z : unused M, z.val = a i ∧ (u z).val = b i) :
    BFEquiv (L := lang) (ω : Ordinal.{0}) n a b := by
  rw [BFEquiv.limit isSuccLimit_omega0]
  intro β lt
  obtain ⟨d,rfl⟩ := lt_omega0.mp lt
  apply InitialCut.Windows.bf (A := A) (B := B) (e := e) (u := u)
  intro l
  obtain ⟨k,hk,w,hw⟩ := m.finiteLevel fin keep (l + 2^d * 2)
  refine ⟨k+1,Nat.lt_succ_of_le hk,w,fun i _ => ?_⟩
  rcases pairs i with ⟨hx,eq⟩ | hu
  · exact .inl (eq ▸ hw ⟨a i,hx⟩)
  · exact .inr hu

end VCSimpler.FO.Auxiliary
