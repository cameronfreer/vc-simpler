module

public import VCSimpler.FO.FaceSeedData
public import VCSimpler.FO.FacePathEntry
public import VCSimpler.FO.FacePathLink

/-! # The transfer clauses on the initial path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels.Placed

open Finset Unsigned Auxiliary

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)] (h : L.Placed)

include h

/-- The diagonal row at threshold one recognizes exactly the placed edge lists. -/
theorem edge (n : ℕ) [NeZero n] (a : Fin (width n) → Base G) :
    MapClause.EdgeAt n a (th G 1) ↔
      ∃ b : Fin (width n) → Vert G n, a = put G n ∘ b ∧ L.Edge n (univ.image b) := by
  unfold MapClause.EdgeAt
  rw [h.row]
  constructor
  · rintro ⟨b, i, j, ha, hi, hj, entry⟩
    obtain rfl : i = 1 := th_inj hi.symm
    obtain rfl : j = 1 := th_inj hj.symm
    have same : b = fun _ => b 0 := by
      funext r
      exact (put G n).injective.comp_left ((congrFun ha r).symm.trans (congrFun ha 0))
    rw [same] at entry
    exact ⟨b 0, congrFun ha 0, (L.entry_const _).mp entry⟩
  · rintro ⟨b, rfl, hb⟩
    exact ⟨fun _ => b, 1, 1, rfl, rfl, rfl, (L.entry_const _).mpr hb⟩

private theorem listed_put {n : ℕ} [NeZero n] {b : Fin (width n) → Vert G n}
    (hb : L.Edge n (univ.image b)) : MapClause.Listed n (put G n ∘ b) (th G 1) :=
  ⟨(h.edge n _).mpr ⟨b, rfl, hb⟩, fun i => (h.vert n _).mpr ⟨b i, rfl⟩,
    (put G n).injective.comp hb.listed_injective⟩

/-- Every active input on the path has a listed output, determined up to permutation. -/
theorem maps (n : ℕ) [NeZero n] : MapLaws n (Base G) := by
  constructor
  · intro z a y tr
    obtain ⟨b, c, rfl, rfl, rfl, link⟩ := (h.tr n z a y).mp tr
    exact ⟨th G 1, (h.node n _).mpr rfl, (h.threshold 1 _).mpr rfl,
      h.listed_put link.source, .inr (h.listed_put link.target)⟩
  · intro z a y tr σ τ
    obtain ⟨b, c, rfl, rfl, rfl, link⟩ := (h.tr n z a y).mp tr
    exact (h.tr n _ _ _).mpr ⟨b ∘ σ, c ∘ τ, rfl, rfl, rfl, link.listed_perm σ τ⟩
  · intro z a y y' tr tr'
    obtain ⟨b, c, _, ha, rfl, link⟩ := (h.tr n z a y).mp tr
    obtain ⟨b', c', _, ha', rfl, link'⟩ := (h.tr n z a y').mp tr'
    have same : b = b' := (put G n).injective.comp_left (ha.symm.trans ha')
    subst b'
    obtain ⟨τ, rfl⟩ := link.listed_unique link'
    exact ⟨τ, rfl⟩
  · rintro z a t ⟨hz, ht, ha⟩
    obtain rfl := (h.threshold 1 t).mp ht
    obtain ⟨b, rfl, hb⟩ := (h.edge n a).mp ha
    obtain ⟨c, link⟩ := hb.listed_total
    exact ⟨put G (n+1) ∘ c, (h.tr n _ _ _).mpr ⟨b, c, (h.node n z).mp hz, rfl, rfl, link⟩⟩

end VCSimpler.FO.FacePool.Levels.Placed
