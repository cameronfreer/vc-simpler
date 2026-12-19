module

public import VCSimpler.FO.FaceSeedData
public import VCSimpler.FO.FacePathEntry
public import VCSimpler.FO.FacePathTables
public import VCSimpler.FO.FacePathWeights

/-! # Row typing and permitted tables on the initial path -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels.Placed

open Finset Unsigned Auxiliary

variable {G X : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)] (h : L.Placed)

include h

/-- A true row lists vertices of a light set and has positive, bounded outputs. -/
theorem typing : RowTyping (Base G) := by
  intro n nz a u v row
  obtain ⟨b, i, j, rfl, rfl, rfl, entry⟩ := (h.row n a u v).mp row
  obtain ⟨pos, le, bound⟩ := L.entry_bounds entry
  refine ⟨fun r k => (h.vert n _).mpr ⟨b r k, rfl⟩, ?_,
    ⟨i, pos.trans le, bound, (h.threshold i _).mpr rfl⟩,
    ⟨j, pos, le.trans bound, (h.threshold j _).mpr rfl⟩⟩
  intro t ht r k s l ne
  have mem (p : Fin n) (q : Fin (width n)) :
      b p q ∈ univ.biUnion (fun z => univ.image (b z)) :=
    mem_biUnion.mpr ⟨p, mem_univ _, mem_image_of_mem _ (mem_univ q)⟩
  have zero := L.mass_eq_zero_iff.mp entry.1 _ (mem r k) _ (mem s l)
  exact (h.weight n _ _ _).mpr ⟨b r k, b s l, rfl, rfl,
    fun eq => ne (congrArg (put G n) eq),
    ((h.threshold 0 t).mp ht).trans (congrArg (th G) zero.symm)⟩

private theorem table_row_iff {n : ℕ} [NeZero n] (a : Family n (width n) (Vert G n))
    (i j : ℕ) :
    Row n (fun r => put G n ∘ a r) (th G i) (th G j) ↔
      L.Entry n (fun r => univ.image (a r)) i j := by
  rw [h.row]
  constructor
  · rintro ⟨b, k, l, eq, hi, hj, entry⟩
    have ab : a = b := funext fun r => funext fun s =>
      (put G n).injective (congrFun (congrFun eq r) s)
    rwa [ab, th_inj hi, th_inj hj]
  exact fun entry => ⟨a, i, j, rfl, rfl, rfl, entry⟩

/-- Decode a light tuple of vertices and read its full table at the named thresholds. -/
theorem tables : TableLaws admitted (Base G) := by
  intro n m nz _ x t ht light
  choose v hv using fun i => (h.vert n (x i)).mp (light.1 i)
  have pairs (i j : Fin m) (ne : i ≠ j) :
      v i ≠ v j ∧ Prefix.pair L.cost e n (v i) (v j) = 0 := by
    obtain ⟨a, b, ha, hb, diff, weight⟩ := (h.weight n _ _ _).mp (light.2 i j ne)
    have ai := (put G n).injective (ha.symm.trans (hv i))
    have bj := (put G n).injective (hb.symm.trans (hv j))
    subst a b
    exact ⟨diff, th_inj (weight.symm.trans ((h.threshold 0 _).mp (ht 0)))⟩
  have inj : Function.Injective v := by
    intro i j eq
    by_contra ne
    exact (pairs i j ne).1 eq
  have zero : Prefix.mass L.cost e n (univ.image v) = 0 := by
    apply L.mass_eq_zero_iff_ne.mpr
    intro a ha b hb ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact (pairs i j (fun eq => ne (congrArg v eq))).2
  have tab : readTable x t =
      (fun a i j => L.Entry n (fun r => univ.image (v ∘ a r)) i.val j.val) := by
    funext a i j
    apply propext
    change Row n (fun r => x ∘ a r) (t i) (t j) ↔ _
    rw [show x = put G n ∘ v from funext hv, (h.threshold _ _).mp (ht i),
      (h.threshold _ _).mp (ht j)]
    exact table_row_iff h (fun r => v ∘ a r) i.val j.val
  rw [tab]
  exact L.permitted inj zero

end VCSimpler.FO.FacePool.Levels.Placed
