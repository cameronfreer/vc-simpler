module

public import VCSimpler.FO.FacePathData

/-! # Transfer of edges and their listings along the prescribed path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels

open Finset Unsigned Auxiliary Prefix

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} {n : ℕ}
  {A B : Finset (Vert G n)} {D E : Finset (Vert G (n+1))}

theorem Link.source (h : L.Link n A D) : L.Edge n A := by
  obtain ⟨x, hx, ha, _⟩ := h
  exact ⟨x, hx, ha⟩

theorem Link.target (h : L.Link n A D) : L.Edge (n+1) D := by
  obtain ⟨x, hx, _, hd⟩ := h
  exact ⟨x, L.persist hx (Nat.le_succ n), hd⟩

theorem Edge.total (h : L.Edge n A) : ∃ D, L.Link n A D := by
  obtain ⟨x, hx, ha⟩ := h
  exact ⟨L.supportAt (n+1) x, x, hx, ha, rfl⟩

theorem Link.unique (h : L.Link n A D) (k : L.Link n A E) : D = E := by
  obtain ⟨x, hx, ha, rfl⟩ := h
  obtain ⟨y, hy, hb, rfl⟩ := k
  exact congrArg (L.supportAt (n+1)) (L.injective hx hy (ha.symm.trans hb))

theorem Link.injective (h : L.Link n A D) (k : L.Link n B D) : A = B := by
  obtain ⟨x, hx, rfl, hd⟩ := h
  obtain ⟨y, hy, rfl, he⟩ := k
  exact congrArg (L.supportAt n) (L.injective (L.persist hx (Nat.le_succ n))
    (L.persist hy (Nat.le_succ n)) (hd.symm.trans he))

/-- Extend the visible support to a transversal and read the width in its presentation. -/
theorem Edge.card (h : L.Edge n A) : A.card = width n := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨s, sub, tr⟩ := hx.2.extend
  obtain ⟨i, _, rfl⟩ := mem_map.mp ((F.mem s x).mpr sub)
  exact (L.present hx.1 s tr).card i

/-- The maximum pair weight on two edges cannot increase under transfer. -/
theorem Link.weight_le (h : L.Link n A D) (k : L.Link n B E) :
    mass L.cost e (n+1) (D ∪ E) ≤ mass L.cost e n (A ∪ B) := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  obtain ⟨y, _, rfl, rfl⟩ := k
  rw [L.support_eq hx.1, L.support_eq (Nat.le_succ_of_le hx.1)]
  exact L.transfer hx.1 x y

/-- Any edge admits a listing of the prescribed length. -/
theorem Edge.listing (h : L.Edge n A) :
    ∃ a : Fin (width n) → Vert G n, univ.image a = A := by
  let f := A.equivFin.trans (finCongr h.card)
  refine ⟨Subtype.val ∘ f.symm, ?_⟩
  ext x
  rw [mem_image]
  exact ⟨fun ⟨i, _, eq⟩ => eq ▸ (f.symm i).property,
    fun hx => ⟨f ⟨x, hx⟩, mem_univ _, by simp⟩⟩

variable {a b : Fin (width n) → Vert G n}
  {y z : Fin (width (n+1)) → Vert G (n+1)}

theorem Edge.listed_injective (h : L.Edge n (univ.image a)) : Function.Injective a := by
  have size : (univ.image a).card = (univ : Finset (Fin (width n))).card := by
    rw [h.card, card_univ, Fintype.card_fin]
  exact fun _ _ eq => (card_image_iff.mp size) (mem_univ _) (mem_univ _) eq

theorem Edge.listed_total (h : L.Edge n (univ.image a)) :
    ∃ y : Fin (width (n+1)) → Vert G (n+1), L.Link n (univ.image a) (univ.image y) := by
  obtain ⟨D, link⟩ := h.total
  obtain ⟨y, eq⟩ := link.target.listing
  exact ⟨y, by rw [eq]; exact link⟩

theorem Link.listed_typed (h : L.Link n (univ.image a) (univ.image y)) :
    (L.Edge n (univ.image a) ∧ Function.Injective a) ∧
    (L.Edge (n+1) (univ.image y) ∧ Function.Injective y) :=
  ⟨⟨h.source, h.source.listed_injective⟩, ⟨h.target, h.target.listed_injective⟩⟩

theorem Link.listed_perm (h : L.Link n (univ.image a) (univ.image y))
    (σ : Equiv.Perm (Fin (width n))) (τ : Equiv.Perm (Fin (width (n+1)))) :
    L.Link n (univ.image (a ∘ σ)) (univ.image (y ∘ τ)) := by
  rw [← image_image, image_univ_equiv, ← image_image, image_univ_equiv]
  exact h

theorem Link.listed_unique (h : L.Link n (univ.image a) (univ.image y))
    (k : L.Link n (univ.image a) (univ.image z)) :
    ∃ τ : Equiv.Perm (Fin (width (n+1))), z = y ∘ τ :=
  Survival.perm_of_image k.target.listed_injective (h.unique k)

theorem Link.listed_injective (h : L.Link n (univ.image a) (univ.image y))
    (k : L.Link n (univ.image b) (univ.image y)) :
    ∃ σ : Equiv.Perm (Fin (width n)), b = a ∘ σ :=
  Survival.perm_of_image k.source.listed_injective (h.injective k)

/-- After any reordering of the input, precisely the reorderings of the output work. -/
theorem Link.listed_iff (h : L.Link n (univ.image a) (univ.image y))
    (σ : Equiv.Perm (Fin (width n))) (z : Fin (width (n+1)) → Vert G (n+1)) :
    L.Link n (univ.image (a ∘ σ)) (univ.image z) ↔
      ∃ τ : Equiv.Perm (Fin (width (n+1))), z = y ∘ τ := by
  refine ⟨(h.listed_perm σ (Equiv.refl _)).listed_unique, ?_⟩
  rintro ⟨τ, rfl⟩
  exact h.listed_perm σ τ

end VCSimpler.FO.FacePool.Levels
