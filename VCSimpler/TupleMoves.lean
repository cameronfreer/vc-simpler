module

public import Mathlib.Data.List.Basic

/-! # Two tuple moves over an atomic base

This argument is independent of the profile construction. Use R for
agreement of tuple types at a cut. The only input about an atomic base
is that each extension of a tuple containing it is compulsory over
every matching tuple. The proof works for any relation with the indicated
coordinate laws and allows arbitrary repetitions in a tuple.
-/

@[expose] public section

namespace VCSimpler.TupleMoves

variable {M : Type*} {R : List M → List M → Prop}

structure CoordinateLaws (R : List M → List M → Prop) : Prop where
  symm : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  len : ∀ {a b}, R a b → a.length = b.length
  take : ∀ {a b} n, R a b → R (a.take n) (b.take n)
  drop : ∀ {a b} n, R a b → R (a.drop n) (b.drop n)
  swap : ∀ {a b x y}, a.length = b.length → R (a ++ x) (b ++ y) → R (x ++ a) (y ++ b)

def Answers (R : List M → List M → Prop) (a b : List M) : Prop :=
  ∀ x, ∃ y, R (a ++ x) (b ++ y)

def Step (R : List M → List M → Prop) (a b : List M) : Prop :=
  R a b ∧ Answers R a b ∧ Answers R b a

def Base (R : List M → List M → Prop) (a : List M) : Prop :=
  ∀ x y, R (a ++ x) y → Answers R (a ++ x) y

variable (law : CoordinateLaws R)
include law

private theorem suffix {x y a b : List M} (len : x.length = y.length)
    (h : R (x ++ a) (y ++ b)) : R a b := by
  have aux (u v : List M) (e : x.length = u.length) : (u ++ v).drop x.length = v := by
    rw [e,List.drop_left]
  simpa only [aux x a rfl,aux y b len] using law.drop x.length h

/-- A single comparison of extension lists detects the base property. -/
theorem transfer_base {a b : List M} (base : Base R a) (h : Step R a b) : Base R b := by
  intro x y m t
  obtain ⟨z,hz⟩ := h.2.2 (x ++ t)
  have len : (b ++ x).length = a.length + x.length := by rw [List.length_append,law.len h.1]
  rw [← List.append_assoc] at hz
  have sub := law.take (b ++ x).length hz
  rw [List.take_left,len,List.take_append] at sub
  rw [List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at sub
  obtain ⟨w,hw⟩ := base _ y (law.trans (law.symm sub) m) (z.drop x.length)
  rw [List.append_assoc,List.take_append_drop] at hw
  exact ⟨w,law.trans hz hw⟩

/-- Keep the base in the match without asking future players to name it. -/
def Based (R : List M → List M → Prop) (x y : List M) : Prop :=
  ∃ a b, Base R a ∧ Base R b ∧ R a b ∧ R (a ++ x) (b ++ y)

theorem based_step {x y : List M} (h : Based R x y) : Step (Based R) x y := by
  refine ⟨h,?_,?_⟩
  · obtain ⟨a,b,p,q,e,m⟩ := h
    intro t
    obtain ⟨u,hu⟩ := p _ _ m t
    exact ⟨u,a,b,p,q,e,by simpa only [List.append_assoc] using hu⟩
  · obtain ⟨a,b,p,q,e,m⟩ := h
    intro t
    obtain ⟨u,hu⟩ := q _ _ (law.symm m) t
    exact ⟨u,b,a,q,p,law.symm e,by simpa only [List.append_assoc] using hu⟩

theorem based_of_two_moves {a x y : List M} (base : Base R a)
    (h : Step (Step R) x y) : Based R x y := by
  obtain ⟨b,m⟩ := h.2.1 a
  have len := law.len h.1.1
  have cut : Step R a b := by
    refine ⟨suffix law len m.1,?_,?_⟩
    · intro t
      obtain ⟨u,hu⟩ := m.2.1 t
      exact ⟨u,suffix law len (by simpa only [List.append_assoc] using hu)⟩
    · intro t
      obtain ⟨u,hu⟩ := m.2.2 t
      exact ⟨u,suffix law len.symm (by simpa only [List.append_assoc] using hu)⟩
  exact ⟨a,b,base,transfer_base law base cut,cut.1,law.swap len m.1⟩

omit law in
private theorem step_mono {S T : List M → List M → Prop}
    (incl : ∀ a b, S a b → T a b) (x y : List M) (h : Step S x y) : Step T x y :=
  ⟨incl _ _ h.1,fun t => (h.2.1 t).imp fun _ => incl _ _,
    fun t => (h.2.2 t).imp fun _ => incl _ _⟩

/-- The second refinement is already stable. -/
theorem two_moves_stable {a : List M} (base : Base R a) :
    Step (Step (Step R)) = Step (Step R) := by
  have zero : ∀ x y, Based R x y → R x y := by
    rintro x y ⟨a,b,_,_,e,m⟩
    exact suffix law (law.len e) m
  have one : ∀ x y, Based R x y → Step R x y :=
    fun _ _ h => step_mono zero _ _ (based_step law h)
  have two : ∀ x y, Based R x y → Step (Step R) x y :=
    fun _ _ h => step_mono one _ _ (based_step law h)
  funext x y
  exact propext ⟨And.left,fun h => step_mono two _ _ (based_step law (based_of_two_moves law base h))⟩

end VCSimpler.TupleMoves
