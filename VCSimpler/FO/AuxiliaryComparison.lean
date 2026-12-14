module

public import VCSimpler.FO.AuxiliaryCloneFinite
public import VCSimpler.FO.AuxiliaryNearSupply

/-! # Comparison paths over finite diagrams

We use the unmarked clone on an ambient model and restrict to finite
closed pieces. After realizing the copy we may discard the path from
which it was copied, retaining its capped similarities and its undefined
maps on the old inputs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Comparison

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Clone Restriction

variable {M N R : Type} {h : ℕ}

/-- The old points, and optionally the whole new path. -/
def piece (h : ℕ) (S : Set M) (new : Prop) : Set (Carrier M h) :=
  {x | match x with
    | .inl y => y ∈ S
    | .inr _ => new}

def lift (h : ℕ) (a : R → M) : Carrier R h → Carrier M h := Sum.map a id

theorem lift_injective {a : R → M} (inj : Function.Injective a) :
    Function.Injective (lift h a) := by
  rintro (x|x) (y|y) eq <;> simp [lift] at eq ⊢
  · exact inj eq
  · exact eq

theorem range_lift (h : ℕ) (a : R → M) :
    Set.range (lift h a) = piece h (Set.range a) True := by
  ext x
  cases x with
  | inl x =>
    constructor
    · rintro ⟨y|y,e⟩
      · exact ⟨y, Sum.inl.inj e⟩
      · cases e
    · rintro ⟨y,rfl⟩
      exact ⟨.inl y,rfl⟩
  | inr j => exact iff_of_true ⟨.inr j,rfl⟩ trivial

private theorem range_old (h : ℕ) (a : R → M) :
    Set.range (Sum.inl ∘ a : R → Carrier M h) = piece h (Set.range a) False := by
  ext x
  cases x with
  | inl x =>
    constructor
    · rintro ⟨y,e⟩
      exact ⟨y, Sum.inl.inj e⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl⟩
  | inr j => exact iff_of_false (by rintro ⟨y,e⟩; cases e) id

variable [lang.Structure M] [lang.Structure N] (P : Clone.Finite.Parameters M h)

/-- The only new closure obligations on old points are the mixed similarities. -/
theorem closed_piece (A : Laws M) {S : Set M} (cl : ClosedThrough (h+1) S)
    (new : Prop) (cap : new → ∀ i ≤ h, ∀ x ∈ S, ∀ t, Cut i (P.path i) P.cut x t → t ∈ S) :
    letI := Clone.Finite.model P
    ClosedThrough (h+1) (piece h S new) := by
  let _ := Clone.Finite.model P
  constructor
  · intro i hi x hx y hy
    have p := (Clone.parent_iff P.path P.cut _ _ _).mp hy
    cases x <;> cases y
    · exact cl.parent _ hi _ hx _ p
    · exact False.elim p
    · exact False.elim p
    · exact hx
  · intro n nz hn z hz a ha y t
    by_cases eq : y = fun _ => z
    · subst y
      exact Set.range_subset_iff.mpr fun _ => hz
    obtain ⟨w,b,c,rfl,rfl,rfl,tr⟩ :=
      Clone.Finite.defined_inv (P := P) (n := n) ⟨t,eq⟩
    have sub : Set.range b ⊆ S := by
      rintro _ ⟨j,rfl⟩
      exact ha (Set.mem_range_self j)
    rintro _ ⟨j,rfl⟩
    exact cl.transfer n hn w hz b sub c tr.1 (Set.mem_range_self j)
  · intro i hi x hx
    obtain ⟨t,rfl,ht⟩ := (Clone.threshold_iff P.path P.cut _ _).mp hx
    exact cl.threshold _ hi _ ht
  · intro i hi x hx y hy t st
    obtain ⟨u,rfl,s⟩ := (Clone.similarity_iff P.path P.cut _ _ _ _).mp st
    cases x <;> cases y
    · exact cl.similarity _ hi _ hx _ hy _ s
    · exact cap hy i (Nat.le_of_lt_succ hi) _ hx _ s.2
    · exact cap hx i (Nat.le_of_lt_succ hi) _ hy _ s.2
    · exact False.elim s
  · intro i hi x hx y hy t wt
    obtain ⟨vx,vy,_,ot⟩ := (Clone.Finite.weights (P := P) A.weights).typed _ _ _ _ wt
    obtain ⟨a,rfl,_⟩ := (Clone.Finite.vertex (P := P) _ _).mp vx
    obtain ⟨b,rfl,_⟩ := (Clone.Finite.vertex (P := P) _ _).mp vy
    obtain ⟨u,rfl,_⟩ := (Clone.inOrder_iff P.path P.cut _).mp ot
    exact cl.weight _ hi _ hx _ hy _ ((Clone.Finite.wt (P := P) _ _ _ _).mp wt)

/-- Every mixed similarity is already in a closed diagram containing
the path and the cap. -/
theorem cut_mem {S : Set M} (cl : ClosedThrough (h+1) S) (hd : P.cut ∈ S)
    (path : ∀ i ≤ h, P.path i ∈ S) (i : ℕ) (hi : i ≤ h)
    (x : M) (hx : x ∈ S) (t : M) (hc : Cut i (P.path i) P.cut x t) : t ∈ S := by
  cases hc with
  | center | high => exact hd
  | low s _ => exact cl.similarity i (Nat.lt_succ_of_le hi) _ (path i hi) _ hx _ s

/-- The full unmarked truth table of a copy over the list a. -/
def Copied (a : R → M) (w : Fin (h+1) → M) : Prop :=
  letI := Clone.Finite.model P
  (diagram (h+1) (lift h a)).Matches (Sum.elim a w)

/-- Apply S5 to the finite portion of the clone. The new points are
fresh over every element of the old set. -/
theorem realize (A : Laws M) (p : Path h P.path) (d : InOrder P.cut)
    (floor : ∀ t, Threshold 0 t → ¬ Below P.cut t)
    {S : Set M} (fin : S.Finite) (cl : ClosedThrough (h+1) S)
    (keep : ∀ x ∈ S, Retained (h+1) x) (hd : P.cut ∈ S)
    (path : ∀ i ≤ h, P.path i ∈ S) :
    ∃ w, Copied P (Subtype.val : S → M) w := by
  let _ := Clone.Finite.model P
  let _ : _root_.Finite S := fin.to_subtype
  let a : S → M := Subtype.val
  let old : S → Carrier M h := Sum.inl ∘ a
  let Q := piece h S True
  have src := Clone.Finite.laws (P := P) (A.finiteLaws_through _) p d floor
  have full : Set.range (lift h a) = Q := by
    rw [range_lift, show Set.range a = S from Subtype.range_val]
  have fq : Q.Finite := full ▸ Set.finite_range _
  have eq : Set.range old = piece h S False := by
    rw [show old = Sum.inl ∘ a from rfl, range_old, show Set.range a = S from Subtype.range_val]
  have root : ClosedThrough (h+1) (Set.range old) := by
    rw [eq]
    exact closed_piece P A cl False False.elim
  have sub : Set.range old ⊆ Q := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have all := closed_piece P A cl True (fun _ => cut_mem P cl hd path)
  have kq : ∀ x ∈ Q, Retained (h+1) x := by
    rintro (x|j) hx
    · rcases keep x hx with o | ⟨i,hi,n⟩ | ⟨i,hi,v⟩
      · exact .inl ((inOrder_old h P.path P.cut _).mpr o)
      · exact .inr (.inl ⟨i,hi,(Clone.node_iff P.path P.cut _ _).mpr n⟩)
      · exact .inr (.inr ⟨i,hi,(Clone.Finite.vertex (P := P) _ _).mpr ⟨_,rfl,v⟩⟩)
    · exact .inr (.inl ⟨j.val,j.isLt,(Clone.node_iff P.path P.cut _ _).mpr rfl⟩)
  have orders : ∀ x ∈ Q, InOrder x → x ∈ Set.range old := by
    intro x hx ho
    obtain ⟨y,rfl,_⟩ := (Clone.inOrder_iff P.path P.cut _).mp ho
    exact ⟨⟨y,hx⟩,rfl⟩
  have mm : (diagram (h+1) old).Matches a :=
    ⟨Subtype.val_injective, fun s t => (Clone.Finite.old (P := P) s.val.2 (a ∘ t)).symm⟩
  obtain ⟨g,mg,fix⟩ := A.extend_many_same_order_from (Nat.succ_pos h) src fq
    (show Function.Injective old from Sum.inl_injective.comp Subtype.val_injective)
    sub root all kq orders mm
  let inc : Carrier S h ↪ Q := {
    toFun x := ⟨lift h a x, full ▸ Set.mem_range_self x⟩
    inj' := fun _ _ e => lift_injective (a := a) Subtype.val_injective (congrArg Subtype.val e) }
  let w (j : Fin (h+1)) := g (inc (.inr j))
  have hw : Sum.elim a w = g ∘ inc := by
    funext x
    cases x with
    | inl x => exact (fix x).symm
    | inr j => rfl
  refine ⟨w, ?_⟩
  unfold Copied
  change (diagram (h+1) (lift h a)).Matches (Sum.elim a w)
  rw [hw]
  exact mg.restrict inc

variable (T : Clone.Finite.Parameters N h) {a : R → M} {b : R → N}

/-- A copy over a larger closed diagram still gives the exact truth
table over a smaller list, which need not contain its original path. -/
theorem Copied.restrict {S : Set M} {w : Fin (h+1) → M}
    (c : Copied P (Subtype.val : S → M) w) (inj : Function.Injective a)
    (sub : Set.range a ⊆ S) : Copied P a w := by
  let j : R → S := fun x => ⟨a x, sub (Set.mem_range_self x)⟩
  have ij : Function.Injective j := fun _ _ e => inj (congrArg Subtype.val e)
  let k : Carrier R h ↪ Carrier S h := ⟨lift h j, lift_injective ij⟩
  let _ := Clone.Finite.model P
  have m := Diagram.Matches.restrict c k
  have u : lift h (Subtype.val : S → M) ∘ k = lift h a := by
    funext x; cases x <;> rfl
  have v : Sum.elim (Subtype.val : S → M) w ∘ k = Sum.elim a w := by
    funext x; cases x <;> rfl
  rw [restrict_eq, u, v] at m
  exact m

theorem Copied.closed {w : Fin (h+1) → M} (c : Copied P a w)
    (A : Laws M) (p : Path h P.path) (d : InOrder P.cut)
    (floor : ∀ t, Threshold 0 t → ¬ Below P.cut t)
    (cl : ClosedThrough (h+1) (Set.range a))
    (cap : ∀ i ≤ h, ∀ x ∈ Set.range a, ∀ t, Cut i (P.path i) P.cut x t → t ∈ Set.range a) :
    ClosedThrough (h+1) (Set.range (Sum.elim a w)) := by
  let _ := Clone.Finite.model P
  have L := Clone.Finite.laws (P := P) (A.finiteLaws_through _) p d floor
  have root : ClosedThrough (h+1) (Set.range (lift h a)) := by
    rw [range_lift]
    exact closed_piece P A cl True (fun _ => cap)
  have small := Restriction.finiteLaws_of_finite L (lift_injective (h := h) (a := a)
    (fun x y eq => Sum.inl.inj (c.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) eq))) root
  exact (Restriction.matched_iff A (h := h+1) rfl c).mp small

theorem Copied.similarity {w : Fin (h+1) → M} (c : Copied P a w)
    (j : Fin (h+1)) (x t : R) :
    Similarity j.val (w j) (a x) (a t) ↔ Cut j.val (P.path j.val) P.cut (a x) (a t) := by
  let _ := Clone.Finite.model P
  have same := eq_diagram (h := h+1) rfl c
  have eq := Restriction.similarity_iff (h+1) (Sum.elim a w) j.val (.inr j) (.inl x) (.inl t)
  rw [← same] at eq
  have e := (eq.trans (and_iff_right j.isLt)).symm.trans
    ((Restriction.similarity_iff (h+1) (lift h a) j.val (.inr j) (.inl x) (.inl t)).trans
      (and_iff_right j.isLt))
  have idj : (copy h j.val : Carrier M h) = .inr j :=
    congrArg Sum.inr (Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt)))
  have sim := Clone.Finite.similarity (P := P) (Nat.le_of_lt_succ j.isLt) (a x) (a t)
  rw [idj] at sim
  exact e.trans sim

private theorem input_iff (A : Laws M) (B : Laws N)
    (p : Path h P.path) (q : Path h T.path)
    (cl : ClosedThrough (h+1) (Set.range a)) (same : diagram (h+1) a = diagram (h+1) b)
    (n : ℕ) [NeZero n] (hn : n ≤ h) (v : Fin (width n) → R) :
    (∃ y, transfer n (P.path n) (a ∘ v) y) ↔ ∃ y, transfer n (T.path n) (b ∘ v) y := by
  obtain ⟨t, et⟩ := cl.threshold 1 (by omega) _ (A.order.threshold_value 1)
  have ta : Threshold 1 (a t) := et.symm ▸ A.order.threshold_value 1
  have tb : Threshold 1 (b t) := by
    have w := (Restriction.threshold_iff _ a 1 t).mpr (show 1 ≤ h+1 ∧ _ from ⟨by omega,ta⟩)
    rw [same] at w
    exact ((Restriction.threshold_iff _ b _ _).mp w).2
  have row : MapClause.EdgeAt n (a ∘ v) (a t) ↔ MapClause.EdgeAt n (b ∘ v) (b t) := by
    have w := Restriction.row_iff (h+1) a n (fun _ => v) t t
    rw [same] at w
    exact (w.trans (and_iff_right (by omega))).symm.trans
      ((Restriction.row_iff (h+1) b n (fun _ => v) t t).trans (and_iff_right (by omega)))
  constructor
  · rintro ⟨y,tr⟩
    obtain ⟨u,_,hu,l,_⟩ := (A.maps n).typed _ _ _ tr
    obtain rfl := (A.order.singleton 1).unique hu ta
    exact (B.maps n).total _ _ _ ⟨q.node n hn,tb,row.mp l.1⟩
  · rintro ⟨y,tr⟩
    obtain ⟨u,_,hu,l,_⟩ := (B.maps n).typed _ _ _ tr
    obtain rfl := (B.order.singleton 1).unique hu tb
    exact (A.maps n).total _ _ _ ⟨p.node n hn,ta,row.mpr l.1⟩

omit [lang.Structure M] in
private theorem packed (n : ℕ) (j : Fin (h+1)) (v : Fin (width n) → R) (a : R → M) :
    lift h a ∘ transferPack n (.inr j) (Sum.inl ∘ v) (fun _ => .inr j) =
      transferPack n (.inr j) (Sum.inl ∘ (a ∘ v)) (fun _ => .inr j) := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp [transferPack,lift]
  | right i => simp [transferPack,lift]

private theorem added_iff (inj : Function.Injective a)
    {k : ℕ} (r : lang.Relations k) (t : Fin k → Carrier R h) :
    Clone.Finite.added P r (lift h a ∘ t) ↔
      ∃ (n : ℕ) (_ : NeZero n) (j : Fin (h+1)) (v : Fin (width n) → R),
        j.val = n ∧ r.val = (transferSymbol n).val ∧
        HEq t (transferPack n (.inr j) (Sum.inl ∘ v) (fun _ => .inr j)) ∧
        ∃ y, transfer n (P.path n) (a ∘ v) y := by
  constructor
  · rintro ⟨n,nz,j,u,ej,er,e,hy⟩
    have ek : k = 1 + width n + width (n+1) := by
      rw [← r.property, er, (transferSymbol n).property]
    subst k
    have eq := eq_of_heq e
    have old (i : Fin (width n)) : ∃ x, a x = u i := by
      have s := congrFun eq (Fin.castAdd _ (Fin.natAdd 1 i))
      simp [transferPack] at s
      cases hx : t (Fin.castAdd (width (n+1)) (Fin.natAdd 1 i)) with
      | inl x =>
        rw [hx] at s
        exact ⟨x,Sum.inl.inj s⟩
      | inr l =>
        rw [hx] at s
        cases s
    choose v hv using old
    have ev : a ∘ v = u := funext hv
    subst u
    refine ⟨n,nz,j,v,ej,er,heq_of_eq ?_,hy⟩
    exact funext fun i => lift_injective inj (congrFun (eq.trans (packed n j v a).symm) i)
  · rintro ⟨n,nz,j,v,ej,er,e,hy⟩
    have ek : k = 1 + width n + width (n+1) := by
      rw [← r.property, er, (transferSymbol n).property]
    subst k
    refine ⟨n,nz,j,a ∘ v,ej,er,heq_of_eq ?_,hy⟩
    rw [eq_of_heq e, packed]

private theorem extra_iff
    (cuts : ∀ i ≤ h, ∀ x t, Cut i (P.path i) P.cut (a x) (a t) ↔
      Cut i (T.path i) T.cut (b x) (b t))
    (k : ℕ) (s : lang.Relations k) (u : Fin k → Carrier R h) :
    extra h P.path P.cut k s (lift h a ∘ u) ↔ extra h T.path T.cut k s (lift h b ∘ u) := by
  match k with
  | 0 | _+4 => rfl
  | 1 =>
    simp only [extra, Function.comp_apply]
    cases u 0 <;> rfl
  | 2 =>
    simp only [extra, Function.comp_apply]
    cases u 0 <;> cases u 1 <;> rfl
  | 3 =>
    simp only [extra, Function.comp_apply]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> try rfl
    all_goals
      simp only [lift, Sum.map_inl, Sum.map_inr, id_eq]
      refine and_congr Iff.rfl (and_congr_right fun eq => ?_)
      exact cuts _ (eq ▸ Nat.le_of_lt_succ (Fin.isLt _)) _ _

private theorem mixed_iff (A : Laws M) (B : Laws N)
    (p : Path h P.path) (q : Path h T.path)
    (cl : ClosedThrough (h+1) (Set.range a)) (same : diagram (h+1) a = diagram (h+1) b)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (cuts : ∀ i ≤ h, ∀ x t, Cut i (P.path i) P.cut (a x) (a t) ↔
      Cut i (T.path i) T.cut (b x) (b t))
    {k : ℕ} (s : lang.Relations k) (u : Fin k → Carrier R h) (j : Fin k) (l : Fin (h+1))
    (hit : u j = .inr l) :
    (Clone.Finite.model P).RelMap s (lift h a ∘ u) ↔
      (Clone.Finite.model T).RelMap s (lift h b ∘ u) := by
  unfold Clone.Finite.model
  dsimp only
  split
  · have no {X : Type} (f : R → X) (v : Fin k → X) :
        lift h f ∘ u ≠ Sum.inl ∘ v := by
      intro eq
      have e := congrFun eq j
      simp [lift,hit] at e
    rw [or_iff_right (by rintro ⟨v,e,_⟩; exact no a v e),
      or_iff_right (by rintro ⟨v,e,_⟩; exact no b v e),
      added_iff P ia, added_iff T ib]
    constructor
    · rintro ⟨n,nz,i,v,ei,er,e,hy⟩
      exact ⟨n,nz,i,v,ei,er,e,(input_iff P T A B p q cl same n (by omega) v).mp hy⟩
    · rintro ⟨n,nz,i,v,ei,er,e,hy⟩
      exact ⟨n,nz,i,v,ei,er,e,(input_iff P T A B p q cl same n (by omega) v).mpr hy⟩
  · unfold Clone.model
    dsimp only
    rw [or_iff_right (by intro ht; have e := ht.1 j; simp [lift,hit] at e),
      or_iff_right (by intro ht; have e := ht.1 j; simp [lift,hit] at e)]
    exact extra_iff P T cuts k s u

/-- All relations, including negative literals and undefined outputs,
match on the enlarged lists if the capped similarities match. -/
theorem compare (A : Laws M) (B : Laws N)
    (p : Path h P.path) (q : Path h T.path)
    (cl : ClosedThrough (h+1) (Set.range a)) (same : diagram (h+1) a = diagram (h+1) b)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (cuts : ∀ i ≤ h, ∀ x t, Cut i (P.path i) P.cut (a x) (a t) ↔
      Cut i (T.path i) T.cut (b x) (b t))
    {w : Fin (h+1) → M} {v : Fin (h+1) → N} (cw : Copied P a w) (cv : Copied T b v) :
    (diagram (h+1) (Sum.elim a w)).Matches (Sum.elim b v) := by
  let _ := Clone.Finite.model P
  let _ := Clone.Finite.model T
  refine ⟨cv.1, ?_⟩
  rintro ⟨s,hs⟩ u
  have l := cw.2 ⟨s,hs⟩ u
  have r := cv.2 ⟨s,hs⟩ u
  refine r.trans (Iff.trans ?_ l.symm)
  by_cases all : ∀ j, ∃ x, u j = .inl x
  · choose x hx using all
    have eq : u = Sum.inl ∘ x := funext hx
    subst u
    have old : (diagram (h+1) a).Matches b := by rw [same]; exact diagram_matches _ _ ib
    exact (Clone.Finite.old (P := T) s.2 (b ∘ x)).trans
      ((old.2 ⟨s,hs⟩ x).trans (Clone.Finite.old (P := P) s.2 (a ∘ x)).symm)
  · obtain ⟨j,hj⟩ := not_forall.mp all
    cases hit : u j with
    | inl x => exact (hj ⟨x,hit⟩).elim
    | inr i => exact (mixed_iff P T A B p q cl same ia ib cuts s.2 u j i hit).symm

/-- Temporarily close with the chosen path and cap. The returned copy
is recorded only over the given list, with its similarity to the path
still witnessed in the ambient model. -/
theorem copy_over (A : Laws M) (p : Path h P.path) (d : InOrder P.cut)
    (floor : ∀ t, Threshold 0 t → ¬ Below P.cut t)
    (fin : (Set.range a).Finite) (inj : Function.Injective a)
    (keep : ∀ x, Retained (h+1) (a x)) :
    ∃ w, Copied P a w ∧ ∀ j : Fin (h+1), Similarity j.val (w j) (P.path j.val) P.cut := by
  let z : Fin (h+1) → M := fun j => P.path j.val
  let S := insert P.cut (Set.range a ∪ Set.range z)
  let D := FiniteClosure.carrier (h+1) S
  have sub : S ⊆ D := FiniteClosure.subset_carrier _ _
  have hs : ∀ x ∈ S, Retained (h+1) x := by
    rintro _ (rfl | ⟨x,rfl⟩ | ⟨j,rfl⟩)
    · exact .inl d
    · exact keep x
    · exact .inr (.inl ⟨_,j.isLt,p.node _ (Nat.le_of_lt_succ j.isLt)⟩)
  have fd : D.Finite := FiniteClosure.carrier_finite A.toLocalLaws _
    ((fin.union (Set.finite_range z)).insert _)
  have cap : P.cut ∈ D := sub (.inl rfl)
  have path (i) (hi : i ≤ h) : P.path i ∈ D :=
    sub (.inr (.inr ⟨⟨i,Nat.lt_succ_of_le hi⟩, rfl⟩))
  obtain ⟨w,c⟩ := realize P A p d floor fd (FiniteClosure.carrier_closed A.toLocalLaws _ _)
    (FiniteClosure.carrier_retained A.toLocalLaws hs) cap path
  refine ⟨w, c.restrict P inj (fun _ hx => sub (.inr (.inl hx))), fun j => ?_⟩
  exact (c.similarity P j ⟨_,path j.val (Nat.le_of_lt_succ j.isLt)⟩ ⟨_,cap⟩).mpr .center

end VCSimpler.FO.Auxiliary.Comparison
