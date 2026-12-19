module

public import VCSimpler.FO.LabelReadSuitable
public import VCSimpler.FO.UnsignedBackAndForth

/-! # Correspondence of survivor points through a generated diagram

The allowed pairs are specified using runs and the direct image of their
edges. This makes sense without enumerating either block or either family.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival Unsigned.System

variable {M N α β : Type} [lang.Structure M] [lang.Structure N]
  {p : ℕ → M} {q : ℕ → N} {i j : ℕ} {a : α → M} {b : α → N}
  {u : β → M} {v : β → N} {A : Laws M} {B : Laws N}
  [DecidableEq M] [DecidableEq N]
  {F : Finset (Run p)} {G : Finset (Run q)}

namespace Match

/-- The entire first set maps onto the second, inside the two carriers. -/
structure Links (m : Match p q i a b) (S : Finset M) (T : Finset N) : Prop where
  left : (S : Set M) ⊆ generated p i a
  right : (T : Set N) ⊆ generated q i b
  mem : ∀ x : generated p i a, x.val ∈ S ↔ m.map x ∈ T

variable {m : Match p q i a b} {S : Finset M} {T U : Finset N}

omit [DecidableEq M] [DecidableEq N] in
theorem Links.symm (h : m.Links S T) : m.symm.Links T S := by
  refine ⟨h.right,h.left,fun y => ?_⟩
  have e : m.map (m.equiv.symm y) = y.val := congrArg Subtype.val (m.equiv.apply_symm_apply y)
  exact e ▸ (h.mem (m.equiv.symm y)).symm

omit [DecidableEq M] [DecidableEq N] in
theorem Links.unique (h : m.Links S T) (k : m.Links S U) : T = U := by
  ext y
  by_cases hy : y ∈ generated q i b
  · rw [← m.range] at hy
    obtain ⟨x,rfl⟩ := hy
    exact (h.mem x).symm.trans (k.mem x)
  · exact iff_of_false (fun ht => hy (h.right ht)) (fun hu => hy (k.right hu))


theorem links_list (m : Match p q i a b) {n : ℕ} (w : Fin n → generated p i a) :
    m.Links (univ.image (Subtype.val ∘ w)) (univ.image (m.map ∘ w)) := by
  constructor
  · rw [range_image]
    rintro _ ⟨j,rfl⟩
    exact (w j).property
  · rw [range_image]
    rintro _ ⟨j,rfl⟩
    exact (m.equiv (w j)).property
  · intro x
    simp only [mem_image,mem_univ,true_and,Function.comp_apply,m.diagram_match.1.eq_iff,
      Subtype.val_inj]

/-- An intrinsic relation on the two quotients, witnessed at this height. -/
def Rel (m : Match p q i a b) (A : Laws M) (B : Laws N) (x : Point A p) (y : Point B q) :=
  ∃ (r : Run p) (t : Run q), point A r = x ∧ point B t = y ∧ m.Links (r.edge i) (t.edge i)

theorem rel_symm {x : Point A p} {y : Point B q} :
    m.symm.Rel B A y x ↔ m.Rel A B x y := by
  constructor <;> rintro ⟨r,t,h,k,l⟩ <;> exact ⟨t,r,k,h,l.symm⟩

end Match

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}

/-- The closed block of surviving points read from a suitable end. -/
noncomputable def Suitable.endBlock [Finite α] (s : Suitable A p i a F)
    (co : A.order.Cofinal) (hp : MarkedPath p) : (system co hp).Block :=
  ⟨F.image (point A),s.block co hp⟩

/-- Equality of the pair relations, with no selected indexing of the points. -/
def Match.Induces (m : Match p q i a b) (d : BlockMatch (system co hp) (system co' hq)) :=
  ∀ x y, d.rel x y ↔ m.Rel A B x y

/-- Predicate on block matches for the round tests. -/
def Allowed (p : ℕ → M) (q : ℕ → N) (i : ℕ) (a : α → M) (b : α → N)
    {A : Laws M} {B : Laws N} [DecidableEq (Point A p)] [DecidableEq (Point B q)]
    {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
    (d : BlockMatch (system co hp) (system co' hq)) :=
  ∃ m : Match p q i a b, m.Induces d

theorem Match.Induces.flip {m : Match p q i a b} (h : m.Induces d) :
    m.symm.Induces d.flip :=
  fun y x => BlockMatch.flip_rel.trans ((h x y).trans rel_symm.symm)

theorem Allowed.flip (h : Allowed p q i a b d) : Allowed q p i b a d.flip := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m.symm,hm.flip⟩

end VCSimpler.FO.Auxiliary.LabelRead
