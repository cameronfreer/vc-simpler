module

public import VCSimpler.FO.FaceWeightBounds

/-! # Installing the mixed weights

Start with the new vertex, the requested relations and provisional pair
weights. Replace only the weights between the new vertex and outside
vertices of the same sort. Both induced structures are unchanged.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped Classical

variable {M : Type} [lang.Structure M] {n : ℕ} [NeZero n]
  {o : OrderLaws M} {P Z Y : Set M} {w : M → M} {y : M}

/-- The argument n is the mathematical level of the new vertex. -/
def Outside (n : ℕ) (y : M) (P : Set M) (x : M) : Prop :=
  Vertex (n-1) x ∧ x ≠ y ∧ x ∉ P

def change (n : ℕ) (y : M) (P : Set M) (w : M → M) (a b t : M) : Prop :=
  if a = y ∧ Outside n y P b then t = w b
  else if b = y ∧ Outside n y P a then t = w a else Weight (n-1) a b t

/-- Update exactly one weight symbol. No new order point is introduced. -/
@[instance_reducible] def model (n : ℕ) (y : M) (P : Set M) (w : M → M) : lang.Structure M where
  RelMap {k} r a := match k, r, a with
    | 3, r, a => if r = weightSymbol (n-1) then change n y P w (a 0) (a 1) (a 2) else RelMap r a
    | _, r, a => RelMap r a

namespace Edit

variable (n : ℕ) (y : M) (P : Set M) (w : M → M)

theorem unchanged {k : ℕ} (r : lang.Relations k) (a : Fin k → M)
    (ne : r.val ≠ (weightSymbol (n-1)).val) :
    (model n y P w).RelMap r a ↔ RelMap r a := by
  match k with
  | 0 | 1 | 2 | _+4 => rfl
  | 3 =>
    change (if r = weightSymbol (n-1) then _ else _) ↔ _
    exact iff_of_eq (ite_eq_right (fun h => ne (congrArg Subtype.val h)))

/-- Agreement on every tuple from the old carrier or the request. -/
theorem on_side {k : ℕ} (r : lang.Relations k) (a : Fin k → M)
    (side : y ∉ Set.range a ∨ Set.range a ⊆ insert y P) :
    (model n y P w).RelMap r a ↔ RelMap r a := by
  match k with
  | 0 | 1 | 2 | _+4 => rfl
  | 3 =>
    have off (i j : Fin 3) : ¬ (a i = y ∧ Outside n y P (a j)) := by
      rintro ⟨h,_,ne,out⟩
      rcases side with s | s
      · exact s ⟨i,h⟩
      · exact out ((s (Set.mem_range_self j)).resolve_left ne)
    change (if r = weightSymbol (n-1) then change n y P w (a 0) (a 1) (a 2) else _) ↔ _
    split
    · next eq =>
      subst r
      rw [change,ite_eq_right (off 0 1),ite_eq_right (off 1 0),Weight]
      rw [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
    · rfl

theorem weight (a b t : M) :
    @Weight M (model n y P w) (n-1) a b t ↔ change n y P w a b t := by
  change (if weightSymbol (n-1) = weightSymbol (n-1) then change n y P w a b t else _) ↔ _
  rw [ite_eq_left rfl]

theorem weight_other {i : ℕ} (ne : i ≠ n-1) (a b t : M) :
    @Weight M (model n y P w) i a b t ↔ Weight i a b t := by
  apply unchanged
  intro eq
  have level (k : ℕ) : (weightSymbol k).val.1 = k+1 := by cases k <;> rfl
  have h := congrArg Sigma.fst eq
  rw [level,level] at h
  exact ne (Nat.succ.inj h)

theorem mixed {x : M} (hx : Outside n y P x) :
    @Weight M (model n y P w) (n-1) y x (w x) := by
  rw [weight,change,ite_eq_left (And.intro rfl hx)]

theorem defined {i : ℕ} [NeZero i] (z : M) (a r) :
    @DefinedTransfer M (model n y P w) i _ z a r ↔ DefinedTransfer i z a r := by
  apply and_congr_left'
  apply unchanged
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne i)
  intro eq
  have ht : (transferSymbol (i+1)).val.1 = i+2 := rfl
  have hw (k : ℕ) : (weightSymbol k).val.1 = k+1 := by cases k <;> rfl
  have lev := congrArg Sigma.fst eq
  rw [ht,hw] at lev
  rw [← Nat.succ.inj lev] at eq
  have impossible : (Sum.inr SignedCode.Transition.transport :
      UnsignedCode.Level ⊕ SignedCode.Transition) = Sum.inl UnsignedCode.Level.weight :=
    eq_of_heq (Sigma.mk.inj eq).2
  contradiction

theorem setWeight {i : ℕ} {S : Set M} {u : M}
    (ok : i ≠ n-1 ∨ y ∉ S ∨ S ⊆ insert y P) :
    @SetWeight M (model n y P w) i S u ↔ SetWeight i S u := by
  have same (a) (ha : a ∈ S) (b) (hb : b ∈ S) (t) :
      @Weight M (model n y P w) i a b t ↔ Weight i a b t := by
    rcases ok with ne | old | req
    · exact weight_other n y P w ne a b t
    · by_cases h : i = n-1
      · subst i
        rw [weight,change,ite_eq_right (fun h : a = y ∧ Outside n y P b => old (h.1 ▸ ha)),
          ite_eq_right (fun h : b = y ∧ Outside n y P a => old (h.1 ▸ hb))]
      · exact weight_other n y P w h a b t
    · by_cases h : i = n-1
      · subst i
        rw [weight,change,ite_eq_right (fun h : a = y ∧ Outside n y P b => h.2.2.2 ((req hb).resolve_left h.2.2.1)),
          ite_eq_right (fun h : b = y ∧ Outside n y P a => h.2.2.2 ((req ha).resolve_left h.2.2.1))]
      · exact weight_other n y P w h a b t
  have eq : @weightValues M (model n y P w) i S = weightValues i S := by
    ext t
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨a,ha,b,hb,v⟩
      exact ⟨a,ha,b,hb,(same a ha b hb t).mp v⟩
    · rintro ⟨a,ha,b,hb,v⟩
      exact ⟨a,ha,b,hb,(same a ha b hb t).mpr v⟩
  unfold SetWeight
  rw [eq]
  rfl

end Edit

namespace Bounds

variable (H : Bounds o n P Z Y w) (vy : Vertex (n-1) y)
include H vy

private theorem cases_weight (i : ℕ) (a b : M) :
    (∀ t, @Weight M (model n y P w) i a b t ↔ Weight i a b t) ∨
      (Vertex i a ∧ Vertex i b ∧ a ≠ b ∧ ∃ t, Below (o.value (i+1)) t ∧
        ∀ u, @Weight M (model n y P w) i a b u ↔ u = t) := by
  by_cases eq : i = n-1
  · subst i
    have gap (x) : Below (o.value (n-1+1)) (w x) :=
      o.trans _ _ _ (o.value_lt (by have := NeZero.pos n; omega)) (H.high x)
    simp only [Edit.weight,change]
    by_cases h : a = y ∧ Outside n y P b
    · obtain ⟨rfl,v,ne,out⟩ := h
      exact .inr ⟨vy,v,ne.symm,_,gap b,fun _ => by rw [ite_eq_left ⟨rfl,v,ne,out⟩]⟩
    simp only [ite_eq_right h]
    by_cases k : b = y ∧ Outside n y P a
    · obtain ⟨rfl,v,ne,out⟩ := k
      exact .inr ⟨v,vy,ne,_,gap a,fun _ => by rw [ite_eq_left ⟨rfl,v,ne,out⟩]⟩
    exact .inl fun _ => by rw [ite_eq_right k]
  · exact .inl (Edit.weight_other n y P w eq a b)

/-- S2 after the replacement, even if the provisional weights on mixed
pairs had different values. -/
theorem weights (W : WeightLaws M) : @WeightLaws M (model n y P w) := by
  refine @WeightLaws.mk M (model n y P w) ?_ ?_ ?_ ?_ ?_
  · intro i a b va vb ne
    rcases H.cases_weight vy i a b with old | ⟨_,_,_,t,_,eq⟩
    · obtain ⟨t,h⟩ := W.total _ _ _ va vb ne
      exact ⟨_,(old _).mpr h⟩
    · exact ⟨t,(eq _).mpr rfl⟩
  · intro i a b u wu
    rcases H.cases_weight vy i a b with old | ⟨va,vb,ne,t,gt,eq⟩
    · exact W.typed _ _ _ _ ((old _).mp wu)
    rw [(eq _).mp wu]
    exact ⟨va,vb,ne,(o.typed _ _ gt).2⟩
  · intro i a b u
    by_cases eq : i = n-1
    · subst i
      rw [Edit.weight,Edit.weight]
      unfold change
      split_ifs <;> first | exact id | exact W.symm _ _ _ _ | grind
    · rw [Edit.weight_other n y P w eq,Edit.weight_other n y P w eq]
      exact W.symm _ _ _ _
  · intro i a b u v t s
    rcases H.cases_weight vy i a b with old | ⟨_,_,_,_,_,eq⟩
    · exact W.unique _ _ _ _ _ ((old _).mp t) ((old _).mp s)
    · exact ((eq _).mp t).trans ((eq _).mp s).symm
  · intro i a b u wu
    rcases H.cases_weight vy i a b with old | ⟨_,_,_,t,gt,eq⟩
    · exact W.gap _ _ _ _ ((old _).mp wu)
    · rw [(eq _).mp wu]
      exact .inr ⟨_,o.threshold_value _,gt⟩

end Bounds

end VCSimpler.FO.Auxiliary.FaceWeight
