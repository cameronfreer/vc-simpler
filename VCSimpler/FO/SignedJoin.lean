module

public import VCSimpler.FO.Signed

/-! # Signed products over a common part

Both sides use the same ambient point type. Their parts lie inside their
respective carriers. Rows outside the union are totalized by all positives.
-/

@[expose] public section

namespace VCSimpler.FO.Signed

open Finset

variable {X : Type} [DecidableEq X] {B W C D R : Finset X} {p q : Signs X}

/-- Agreement on a common part transports changes supported there. -/
theorem Signs.transfer (b : q.part C)
    (parts : ∀ U ⊆ C, p.part U ↔ q.part U)
    (same : ∀ U ⊆ C, p.pos U = q.pos U)
    (sub : B ⊆ C) (h : p.Change B W) : q.Change B W := by
  refine ⟨h.1, fun U hu keep => ?_⟩
  have cut := (parts _ inter_subset_left).mpr (q.inter b hu)
  have e : B ∩ (C ∩ U) = B ∩ U := by rw [← inter_assoc, inter_eq_left.mpr sub]
  have force := h.2 _ cut
  rw [e, same _ (inter_subset_left.trans sub)] at force
  exact force keep

/-- The two keep laws are just the sign clause of rule (3) on the overlap.
An optional exceptional mask must be mixed and not based on the overlap
on the left. Use none for the ordinary product. -/
structure Join (X : Type) [DecidableEq X] where
  C : Finset X
  D : Finset X
  p : Signs X
  q : Signs X
  left : p.part C
  right : q.part D
  boundL : ∀ U, p.part U → U ⊆ C
  boundR : ∀ U, q.part U → U ⊆ D
  rootL : p.part (C ∩ D)
  rootR : q.part (C ∩ D)
  parts : ∀ U ⊆ C ∩ D, p.part U ↔ q.part U
  same : ∀ U ⊆ C ∩ D, p.pos U = q.pos U
  keepL : ∀ U ⊆ C, p.Based U (C ∩ D) → p.pos (U ∩ (C ∩ D)) = p.pos U
  keepR : ∀ U ⊆ D, q.Based U (C ∩ D) → q.pos (U ∩ (C ∩ D)) = q.pos U
  T : Option (Finset X)
  special : ∀ U, T = some U → U ⊆ C ∪ D ∧ ¬ U ⊆ C ∧ ¬ p.Based (U ∩ C) (C ∩ D)

namespace Join

variable (j : Join X)

abbrev root := j.C ∩ j.D
abbrev leftBased (B : Finset X) := j.p.Based (B ∩ j.C) j.root
abbrev rightBased (B : Finset X) := j.q.Based (B ∩ j.D) j.root

theorem both (l : j.leftBased B) (r : j.rightBased B) :
    j.p.pos (B ∩ j.C) = j.q.pos (B ∩ j.D) := by
  rw [← j.keepL _ inter_subset_right l, ← j.keepR _ inter_subset_right r,
    inter_assoc, inter_assoc B j.D, inter_eq_right.mpr inter_subset_left,
    inter_eq_right.mpr inter_subset_right]
  exact j.same _ inter_subset_right

def pos (B : Finset X) : Finset X := by
  letI : Decidable (j.leftBased B) := inferInstanceAs (Decidable (j.p.pos (B ∩ j.C) ⊆ j.root))
  letI : Decidable (j.rightBased B) := inferInstanceAs (Decidable (j.q.pos (B ∩ j.D) ⊆ j.root))
  exact if B ⊆ j.C ∪ j.D then
    if j.T = some B ∨ j.rightBased B then j.p.pos (B ∩ j.C)
    else if j.leftBased B then j.q.pos (B ∩ j.D)
    else j.p.pos (B ∩ j.C) ∪ j.q.pos (B ∩ j.D)
  else B

theorem pos_left (h : B ⊆ j.C) : j.pos B = j.p.pos B := by
  have r : j.rightBased B := (j.q.sub _).trans (inter_subset_inter_right h)
  simp [pos, (show B ⊆ j.C ∪ j.D from h.trans subset_union_left), r, inter_eq_left.mpr h]

theorem pos_right (h : B ⊆ j.D) : j.pos B = j.q.pos B := by
  have l : j.leftBased B := (j.p.sub _).trans
    (subset_inter inter_subset_right (inter_subset_left.trans h))
  have ne : j.T ≠ some B := fun e => (j.special _ e).2.2 l
  unfold pos
  rw [ite_eq_left (h.trans subset_union_right)]
  split_ifs with a
  · rw [j.both l (a.resolve_left ne), inter_eq_left.mpr h]
  · rw [inter_eq_left.mpr h]

theorem sub (B : Finset X) : j.pos B ⊆ B := by
  have l := (j.p.sub (B ∩ j.C)).trans inter_subset_left
  have r := (j.q.sub (B ∩ j.D)).trans inter_subset_left
  unfold pos
  split_ifs
  · exact l
  · exact r
  · exact union_subset l r
  · exact Subset.refl _

theorem live (h : B.Nonempty) : (j.pos B).Nonempty := by
  by_cases l : B ⊆ j.C
  · rw [j.pos_left l]
    exact j.p.live h
  by_cases r : B ⊆ j.D
  · rw [j.pos_right r]
    exact j.q.live h
  by_cases sub : B ⊆ j.C ∪ j.D
  · have lc : (B ∩ j.C).Nonempty := by
      obtain ⟨x, hx, out⟩ := not_subset.mp r
      exact ⟨x, mem_inter.mpr ⟨hx, (mem_union.mp (sub hx)).resolve_right out⟩⟩
    have rd : (B ∩ j.D).Nonempty := by
      obtain ⟨x, hx, out⟩ := not_subset.mp l
      exact ⟨x, mem_inter.mpr ⟨hx, (mem_union.mp (sub hx)).resolve_left out⟩⟩
    unfold pos
    rw [ite_eq_left sub]
    split_ifs
    · exact j.p.live lc
    · exact j.q.live rd
    · exact (j.p.live lc).mono subset_union_left
  · simpa [pos, sub] using h

def Part (U : Finset X) := U = j.C ∪ j.D ∨ j.p.part U ∨ j.q.part U

theorem part_sub (h : j.Part B) : B ⊆ j.C ∪ j.D := by
  rcases h with rfl | l | r
  · exact Subset.refl _
  · exact (j.boundL _ l).trans subset_union_left
  · exact (j.boundR _ r).trans subset_union_right

theorem cross (l : j.p.part B) (r : j.q.part W) : j.p.part (B ∩ W) := by
  have a := (j.parts _ inter_subset_right).mpr (j.q.inter r j.rootR)
  have h : B ∩ W ⊆ j.root := inter_subset_inter (j.boundL _ l) (j.boundR _ r)
  have z := j.p.inter l a
  rw [← inter_assoc, inter_eq_left.mpr h] at z
  exact z

def signs : Signs X where
  part := j.Part
  pos := j.pos
  sub := j.sub
  live := j.live
  inter := by
    intro U V u v
    have us := j.part_sub u
    have vs := j.part_sub v
    rcases u with rfl | l | r
    · rwa [inter_eq_right.mpr vs]
    · rcases v with rfl | a | b
      · rw [inter_eq_left.mpr us]
        exact .inr (.inl l)
      · exact .inr (.inl (j.p.inter l a))
      · exact .inr (.inl (j.cross l b))
    · rcases v with rfl | a | b
      · rw [inter_eq_left.mpr us]
        exact .inr (.inr r)
      · rw [inter_comm]
        exact .inr (.inl (j.cross a r))
      · exact .inr (.inr (j.q.inter r b))


theorem based_left (sub : B ⊆ j.C ∪ j.D) :
    j.signs.Based B j.C ↔ j.rightBased B ∨ j.T = some B := by
  change j.pos B ⊆ j.C ↔ _
  have l := (j.p.sub (B ∩ j.C)).trans inter_subset_right
  have r := (j.q.sub (B ∩ j.D)).trans inter_subset_right
  unfold pos
  rw [ite_eq_left sub]
  split_ifs with a
  · exact iff_of_true l a.symm
  · exact iff_of_false (fun h => a (.inr (subset_inter h r))) (fun h => a h.symm)
  · exact iff_of_false (fun h => a (.inr (subset_inter (union_subset_right h) r)))
      (fun h => a h.symm)

theorem based_right (sub : B ⊆ j.C ∪ j.D) :
    j.signs.Based B j.D ↔ j.leftBased B := by
  change j.pos B ⊆ j.D ↔ _
  have l := (j.p.sub (B ∩ j.C)).trans inter_subset_right
  have r := (j.q.sub (B ∩ j.D)).trans inter_subset_right
  unfold pos
  rw [ite_eq_left sub]
  split_ifs with a b
  · exact ⟨fun h => subset_inter l h, fun h => h.trans inter_subset_right⟩
  · exact iff_of_true r b
  · exact iff_of_false (fun h => b (subset_inter l (union_subset_left h))) b

theorem override_pos (e : j.T = some B) : j.signs.pos B = j.p.pos (B ∩ j.C) := by
  change j.pos B = _
  simp [pos, (j.special B e).1, e]

private theorem restrictSide (inc : ∀ U, p.part U → q.part U)
    (bd : ∀ U, p.part U → U ⊆ C) (eq : ∀ U ⊆ C, q.pos U = p.pos U)
    (h : q.Change B W) : p.Change (B ∩ C) (W ∩ C) := by
  refine ⟨inter_subset_inter_right h.1, fun U hu keep => ?_⟩
  rw [inter_assoc, inter_eq_right.mpr (bd _ hu)] at keep ⊢
  refine subset_inter (h.2 _ (inc _ hu) ?_) (inter_subset_right.trans (bd _ hu))
  rw [eq _ (inter_subset_right.trans (bd _ hu))]
  exact keep.trans inter_subset_left

theorem restrict_left (h : j.signs.Change B W) :
    j.p.Change (B ∩ j.C) (W ∩ j.C) :=
  restrictSide (fun _ u => Or.inr (Or.inl u)) j.boundL (fun _ => j.pos_left) h

theorem restrict_right (h : j.signs.Change B W) :
    j.q.Change (B ∩ j.D) (W ∩ j.D) :=
  restrictSide (fun _ u => Or.inr (Or.inr u)) j.boundR (fun _ => j.pos_right) h

private theorem inherited (bd : ∀ U, p.part U → U ⊆ C)
    (eq : ∀ U ⊆ C, q.pos U = p.pos U)
    (h : p.Change (B ∩ C) (W ∩ C)) {U} (hu : p.part U)
    (keep : q.pos (B ∩ U) ⊆ W) : B ∩ U ⊆ W := by
  have sub : B ∩ U ⊆ C := inter_subset_right.trans (bd _ hu)
  have force := h.2 _ hu
  rw [inter_assoc, inter_eq_right.mpr (bd _ hu)] at force
  rw [eq _ sub] at keep
  exact (force (subset_inter keep ((p.sub _).trans sub))).trans inter_subset_left

private theorem fixesSide (whole : p.part C)
    (h : p.Change (B ∩ C) (W ∩ C)) (keep : p.pos (B ∩ C) ⊆ W) :
    B ∩ C ⊆ W := by
  have force := h.2 _ whole
  rw [inter_assoc, inter_self] at force
  exact (force (subset_inter keep ((p.sub _).trans inter_subset_right))).trans inter_subset_left

/-- The exceptional mask cannot shrink while keeping its left trace. -/
def Guard (B W : Finset X) := j.T = some B → B ∩ j.C ⊆ W → B ⊆ W

theorem guard (h : j.signs.Change B W) : j.Guard B W := by
  intro e keep
  have force := h.2 _ (show j.Part (j.C ∪ j.D) from .inl rfl)
  rw [inter_eq_left.mpr (j.special _ e).1, j.override_pos e] at force
  exact force ((j.p.sub _).trans keep)

private theorem whole_force (sub : B ⊆ j.C ∪ j.D)
    (l : j.p.Change (B ∩ j.C) (W ∩ j.C))
    (r : j.q.Change (B ∩ j.D) (W ∩ j.D))
    (g : j.Guard B W) (keep : j.pos B ⊆ W) : B ⊆ W := by
  have cover (a : B ∩ j.C ⊆ W) (b : B ∩ j.D ⊆ W) : B ⊆ W := by
    simpa only [← inter_union_distrib_left, inter_eq_left.mpr sub] using union_subset a b
  have lc := fixesSide j.left l
  have rd := fixesSide j.right r
  unfold pos at keep
  rw [ite_eq_left sub] at keep
  split_ifs at keep with a b
  · have full := lc keep
    rcases a with e | base
    · exact g e full
    · exact cover full (rd ((subset_inter ((j.q.sub _).trans inter_subset_left)
        (base.trans inter_subset_left)).trans full))
  · have full := rd keep
    exact cover (lc ((subset_inter ((j.p.sub _).trans inter_subset_left)
      (b.trans inter_subset_right)).trans full)) full
  · exact cover (lc (union_subset_left keep)) (rd (union_subset_right keep))

theorem change_iff (sub : B ⊆ j.C ∪ j.D) :
    j.signs.Change B W ↔ W ⊆ B ∧ j.p.Change (B ∩ j.C) (W ∩ j.C) ∧
      j.q.Change (B ∩ j.D) (W ∩ j.D) ∧ j.Guard B W := by
  refine ⟨fun h => ⟨h.1, j.restrict_left h, j.restrict_right h, j.guard h⟩, ?_⟩
  rintro ⟨w, l, r, g⟩
  refine ⟨w, fun U hu keep => ?_⟩
  change j.Part U at hu
  rcases hu with rfl | a | b
  · rw [inter_eq_left.mpr sub] at keep ⊢
    exact j.whole_force sub l r g keep
  · exact inherited j.boundL (fun _ => j.pos_left) l a keep
  · exact inherited j.boundR (fun _ => j.pos_right) r b keep


/-- Away from T the coordinate tests suffice for every submask. -/
theorem ordinary_change (sub : B ⊆ j.C ∪ j.D) (w : W ⊆ B) (ne : j.T ≠ some B) :
    j.signs.Change B W ↔ j.p.Change (B ∩ j.C) (W ∩ j.C) ∧
      j.q.Change (B ∩ j.D) (W ∩ j.D) := by
  have g : j.Guard B W := fun e => (ne e).elim
  rw [j.change_iff sub]
  simp only [w, g, and_true, true_and]

/-- Rule (1) for one side over the overlap, restricted to its carrier. -/
def Lifts (p : Signs X) (C A : Finset X) :=
  ∀ {U V}, U ⊆ C → p.Change (U ∩ A) V →
    ∃ S, p.Change U S ∧ S ∩ A = V ∧ p.Based S A

private theorem partner {A : Finset X} (ac : A ⊆ C) (ad : A ⊆ D)
    (root : A = C ∩ D) (a : p.part A) (b : q.part A)
    (parts : ∀ U ⊆ A, p.part U ↔ q.part U)
    (same : ∀ U ⊆ A, p.pos U = q.pos U)
    (lift : Lifts q D A) (h : p.Change (B ∩ C) R) :
    ∃ S, q.Change (B ∩ D) S ∧ S ∩ C = R ∩ D ∧ q.Based S A := by
  have tr := p.trace a h
  rw [inter_assoc, inter_eq_right.mpr ac] at tr
  have req := Signs.transfer b parts same inter_subset_right tr
  have e : B ∩ D ∩ A = B ∩ A := by rw [inter_assoc, inter_eq_right.mpr ad]
  obtain ⟨S, hs, eq, base⟩ := lift (U := B ∩ D) inter_subset_right (e.symm ▸ req)
  refine ⟨S, hs, ?_, base⟩
  have sc : S ∩ A = S ∩ C := by
    rw [root, inter_comm C D, ← inter_assoc, inter_eq_left.mpr (hs.1.trans inter_subset_right)]
  have rd : R ∩ A = R ∩ D := by
    rw [root, ← inter_assoc, inter_eq_left.mpr (h.1.trans inter_subset_right)]
  exact sc.symm.trans (eq.trans rd)

private theorem glue {S : Finset X} (r : R ⊆ B ∩ C) (s : S ⊆ B ∩ D)
    (eq : S ∩ C = R ∩ D) :
    R ∪ S ⊆ B ∧ (R ∪ S) ∩ C = R ∧ (R ∪ S) ∩ D = S := by
  refine ⟨union_subset (r.trans inter_subset_left) (s.trans inter_subset_left), ?_, ?_⟩
  · rw [union_inter_distrib_right, inter_eq_left.mpr (r.trans inter_subset_right),
      eq, union_eq_left.mpr inter_subset_left]
  · rw [union_inter_distrib_right, inter_eq_left.mpr (s.trans inter_subset_right),
      ← eq, union_eq_right.mpr inter_subset_left]

/-- For an unchanged left request at T, take T itself. Otherwise the
opposite lift based on the overlap yields a lift based on the left. -/
theorem lift_left (lift : Lifts j.q j.D j.root) (sub : B ⊆ j.C ∪ j.D)
    (h : j.p.Change (B ∩ j.C) R) :
    ∃ W, j.signs.Change B W ∧ W ∩ j.C = R ∧ j.signs.Based W j.C := by
  by_cases ex : j.T = some B ∧ B ∩ j.C ⊆ R
  · exact ⟨B, j.signs.refl B, Finset.Subset.antisymm ex.2 h.1,
      (j.based_left sub).mpr (.inr ex.1)⟩
  obtain ⟨S, hs, eq, base⟩ := partner inter_subset_left inter_subset_right rfl
    j.rootL j.rootR j.parts j.same lift h
  obtain ⟨w, l, r⟩ := glue h.1 hs.1 eq
  refine ⟨R ∪ S, (j.change_iff sub).mpr ⟨w, l.symm ▸ h, r.symm ▸ hs, ?_⟩, l,
    (j.based_left (w.trans sub)).mpr (.inl ?_)⟩
  · intro e keep
    exact (ex ⟨e, (subset_inter keep inter_subset_right).trans l.subset⟩).elim
  · unfold rightBased
    rwa [r]

/-- The left lift is based on the overlap. At T this forces a strict
left shrink, so even the exceptional whole-mask test is satisfied. -/
theorem lift_right (lift : Lifts j.p j.C j.root) (sub : B ⊆ j.C ∪ j.D)
    (h : j.q.Change (B ∩ j.D) R) :
    ∃ W, j.signs.Change B W ∧ W ∩ j.D = R ∧ j.signs.Based W j.D := by
  obtain ⟨S, hs, eq, base⟩ := partner inter_subset_right inter_subset_left
    (inter_comm j.C j.D) j.rootR j.rootL (fun U u => (j.parts U u).symm)
    (fun U u => (j.same U u).symm) lift h
  obtain ⟨w, r, l⟩ := glue h.1 hs.1 eq
  refine ⟨R ∪ S, (j.change_iff sub).mpr ⟨w, l.symm ▸ hs, r.symm ▸ h, ?_⟩, r,
    (j.based_right (w.trans sub)).mpr ?_⟩
  · intro e keep
    have full : B ∩ j.C = S :=
      Finset.Subset.antisymm ((subset_inter keep inter_subset_right).trans l.subset) hs.1
    exact ((j.special _ e).2.2 (full.symm ▸ base)).elim
  · unfold leftBased
    rwa [l]


/-- The sign clause of rule (3) on the left, including the override. -/
theorem keep_left (sub : B ⊆ j.C ∪ j.D) (base : j.signs.Based B j.C) :
    j.signs.pos B = j.p.pos (B ∩ j.C) := by
  change j.pos B = _
  unfold pos
  rw [ite_eq_left sub, ite_eq_left ((j.based_left sub).mp base).symm]

theorem keep_right (sub : B ⊆ j.C ∪ j.D) (base : j.signs.Based B j.D) :
    j.signs.pos B = j.q.pos (B ∩ j.D) := by
  have l := (j.based_right sub).mp base
  change j.pos B = _
  unfold pos
  rw [ite_eq_left sub]
  split_ifs with a
  · exact j.both l (a.resolve_left (fun e => (j.special _ e).2.2 l))
  · rfl

private theorem compose_lift {A : Finset X} (ac : A ⊆ C)
    (restrict : ∀ {U V}, p.Change U V → q.Change (U ∩ C) (V ∩ C))
    (lift : ∀ {S}, q.Change (B ∩ C) S → ∃ W, p.Change B W ∧ W ∩ C = S ∧ p.Based W C)
    (keep : ∀ {W}, W ⊆ B → p.Based W C → p.pos W = q.pos (W ∩ C))
    (inner : Lifts q C A) (h : p.Change (B ∩ A) R) :
    ∃ W, p.Change B W ∧ W ∩ A = R ∧ p.Based W A := by
  have req := restrict h
  rw [inter_assoc, inter_eq_left.mpr ac, inter_eq_left.mpr
    (h.1.trans (inter_subset_right.trans ac))] at req
  have cut : B ∩ C ∩ A = B ∩ A := by rw [inter_assoc, inter_eq_right.mpr ac]
  obtain ⟨S, hs, eq, base⟩ := inner (U := B ∩ C) inter_subset_right (cut.symm ▸ req)
  obtain ⟨W, hw, wc, wb⟩ := lift hs
  refine ⟨W, hw, ?_, ?_⟩
  · rw [← wc, inter_assoc, inter_eq_right.mpr ac] at eq
    exact eq
  · unfold Signs.Based
    rw [keep hw.1 wb, wc]
    exact base

/-- Rule (1) passes from both inputs to every part of the product. -/
theorem lift_part (pl : ∀ A, j.p.part A → Lifts j.p j.C A)
    (qr : ∀ A, j.q.part A → Lifts j.q j.D A)
    {A : Finset X} (a : j.signs.part A) : Lifts j.signs (j.C ∪ j.D) A := by
  intro B R sub h
  change j.Part A at a
  rcases a with rfl | l | r
  · rw [inter_eq_left.mpr sub] at h
    have small := h.1.trans sub
    exact ⟨R, h, inter_eq_left.mpr small, (j.signs.sub _).trans small⟩
  · exact compose_lift (j.boundL _ l) j.restrict_left
      (j.lift_left (qr _ j.rootR) sub) (fun w => j.keep_left (w.trans sub)) (pl _ l) h
  · exact compose_lift (j.boundR _ r) j.restrict_right
      (j.lift_right (pl _ j.rootL) sub) (fun w => j.keep_right (w.trans sub)) (qr _ r) h

end Join
end VCSimpler.FO.Signed
