module

public import VCSimpler.FO.FacePathData

/-! # Numerical entries along the prescribed path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels

open Finset Unsigned Prefix

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

theorem entry_bounds [DecidableEq X] [NeZero n] {a : Fin n → Finset (Vert G n)}
    {i j : ℕ} (h : L.Entry n a i j) : 1 ≤ j ∧ j ≤ i ∧ i ≤ n := by
  obtain ⟨_, x, _, rfl, rfl⟩ := h
  have mem : x 0 ∈ univ.image x := mem_image_of_mem _ (mem_univ _)
  exact ⟨F.atlas.data.positive mem, F.atlas.data.le mem,
    (F.atlas.data.bound _).trans (card_image_le.trans (by simp))⟩

/-- A visible list representing the edges determines both numerical entries. -/
theorem entry_iff_of_list [DecidableEq X] [NeZero n] {a : Fin n → Finset (Vert G n)}
    {x : Fin n → X} (light : mass L.cost e n (univ.biUnion a) = 0)
    (rep : ∀ r, L.Visible n (x r) ∧ a r = L.supportAt n (x r)) (i j : ℕ) :
    L.Entry n a i j ↔
      i = F.atlas.data.grade (univ.image x) ∧ j = F.atlas.data.row (univ.image x) (x 0) := by
  constructor
  · rintro ⟨_, y, hy, grade, row⟩
    have eq : y = x := funext fun r =>
      L.injective (hy r).1 (rep r).1 ((hy r).2.symm.trans (rep r).2)
    subst y
    exact ⟨grade, row⟩
  exact fun h => ⟨light, x, rep, h⟩

/-- A single visible point gives a light edge, with singleton grade and row one. -/
theorem entry_const [DecidableEq X] [NeZero n] (E : Finset (Vert G n)) :
    L.Entry n (fun _ => E) 1 1 ↔ L.Edge n E := by
  constructor
  · rintro ⟨_, x, rep, _⟩
    exact ⟨x 0, rep 0⟩
  rintro ⟨x, hx, rfl⟩
  refine ⟨?_, fun _ => x, fun _ => ⟨hx, rfl⟩, ?_⟩
  · apply Nat.eq_zero_of_le_zero
    unfold mass
    refine Finset.sup_le fun u hu => Finset.sup_le fun v hv => ?_
    cases u with
    | inl => exact Nat.zero_le _
    | inr g =>
      cases v with
      | inl => exact Nat.zero_le _
      | inr k =>
        obtain ⟨_, _, hg⟩ := mem_biUnion.mp hu
        obtain ⟨_, _, hk⟩ := mem_biUnion.mp hv
        exact (hx.2 g ((L.tags hx.1 x g).mp hg) k ((L.tags hx.1 x k).mp hk)).le
  · exact (UnsignedCode.diagonal F.atlas.data id (n := n) x 1 1).mpr ⟨rfl, rfl⟩

/-- The padded list has the same set of points and the same first point. -/
theorem entry_next [DecidableEq X] [NeZero n] {a : Fin n → Finset (Vert G n)}
    {b : Fin n → Finset (Vert G (n+1))} (links : ∀ r, L.Link n (a r) (b r))
    (light : Prefix.mass L.cost e n (univ.biUnion a) = 0) (i j : ℕ) :
    L.Entry n a i j ↔ L.Entry (n+1) (fun r => b (Fin.cases 0 id r)) i j := by
  choose x vis ha hb using links
  have later (r) := L.persist (vis r) (Nat.le_succ n)
  let pad : Fin (n+1) → Fin n := fun r => Fin.cases 0 id r
  have nextLight : mass L.cost e (n+1) (univ.biUnion fun r => b (pad r)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← light]
    apply mass_le L.cost e (Nat.le_succ n)
    intro g hg
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp hg
    refine mem_biUnion.mpr ⟨pad r, mem_univ _, ?_⟩
    rw [ha, L.tags (vis (pad r)).1]
    rw [hb, L.tags (later (pad r)).1] at hr
    exact hr
  have image_eq : univ.image (fun r => x (pad r)) = univ.image x := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨r, h⟩ => ⟨pad r, h⟩, fun ⟨r, h⟩ => ⟨r.succ, by simpa [pad] using h⟩⟩
  rw [L.entry_iff_of_list (x := x) light (fun r => ⟨vis r, ha r⟩),
    L.entry_iff_of_list (x := fun r => x (pad r)) nextLight
      (fun r => ⟨later (pad r), hb (pad r)⟩), image_eq]
  rfl

end VCSimpler.FO.FacePool.Levels
