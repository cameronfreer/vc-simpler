module

public import VCSimpler.FO.AuxiliaryTableTheory
public import VCSimpler.FO.AuxiliaryRowTyping

/-! # Why S3 need only check lightness and the output range on positive tuples

Each tuple fits in a single light-set check, even before we know that
its lists enumerate sets of the right cardinality. The checked table
then forces both injectivity of each list and the diagonal edge test.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open Finset FirstOrder FirstOrder.Language UnsignedCode

variable {M : Type} [lang.Structure M] {n m : ℕ} [NeZero n] {menu : Menu}

def first (n : ℕ) [NeZero n] : Fin (n+1) :=
  ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem Permitted.edges {q : Table n m} (h : Permitted menu q)
    {a i j} (ha : q a i j) (r : Fin n) :
    Function.Injective (a r) ∧ q (fun _ => a r) (first n) (first n) := by
  obtain ⟨k, _, p, _, s, _, hw, _, _, read⟩ := h
  obtain ⟨c,hc,_,_⟩ := (read a i j).mp ha
  constructor
  · have size : (univ.image (a r)).card = (univ : Finset (Fin (width n))).card := by
      rw [hc r, hw, card_univ, Fintype.card_fin]
    have inj := card_image_iff.mp size
    exact fun _ _ e => inj (mem_univ _) (mem_univ _) e
  · refine (read _ _ _).mpr ⟨fun _ => c r, fun _ => hc r, ?_⟩
    exact (diagonal p id (n := n) (c r) 1 1).mpr ⟨rfl,rfl⟩

theorem TableLaws.edges (laws : TableLaws menu M)
    {a : Fin n → Fin (width n) → M} {t : Fin (n+1) → M}
    (ht : ∀ i, Threshold i.val (t i))
    (vert : ∀ i j, Vertex (n-1) (a i j))
    (light : ∀ i j r s, a i j ≠ a r s → Weight (n-1) (a i j) (a r s) (t 0))
    {i j} (pos : Row n a (t i) (t j)) (r : Fin n) :
    Function.Injective (a r) ∧ Row n (fun _ => a r) (t (first n)) (t (first n)) := by
  classical
  let X := Set.range (Function.uncurry a)
  let _ := (Set.finite_range (Function.uncurry a)).fintype
  let k := Fintype.card X
  let e : X ≃ Fin k := Fintype.equivFin X
  let x : Fin k → M := Subtype.val ∘ e.symm
  let f : Lists n k := fun p q => e ⟨a p q, (show a p q ∈ X from ⟨(p,q),rfl⟩)⟩
  have comp : ∀ p, x ∘ f p = a p := by
    intro p
    funext q
    simp [x, f]
  have inj : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have onto : ∀ i, ∃ p q, x i = a p q := by
    intro i
    obtain ⟨⟨p,q⟩, h⟩ := (e.symm i).property
    exact ⟨p,q,h.symm⟩
  have lx : Light (n-1) x (t 0) := by
    constructor
    · intro i
      obtain ⟨p,q,h⟩ := onto i
      exact h.symm ▸ vert p q
    · intro i j ne
      have hne := inj.ne ne
      obtain ⟨p,q,h⟩ := onto i
      obtain ⟨u,v,h'⟩ := onto j
      rw [h,h'] at hne ⊢
      exact light _ _ _ _ hne
  have size : k ≤ (n+1) * width n := by
    have h := Fintype.card_range_le (Function.uncurry a)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have read : readTable x t f i j := by simpa only [readTable, comp] using pos
  obtain ⟨unique,diag⟩ := (laws n k size x t ht lx).edges read r
  rw [← comp r]
  exact ⟨inj.comp unique, diag⟩

/-- The two clauses omitted from the raw syntax hold on every positive tuple. -/
theorem RowTyped.edges (ord : OrderLaws M) (laws : TableLaws menu M)
    {a : Fin n → Fin (width n) → M} {u v : M}
    (typed : RowTyped n a u v) (pos : Row n a u v) (r : Fin n) :
    Function.Injective (a r) ∧ Row n (fun _ => a r) (ord.value 1) (ord.value 1) := by
  obtain ⟨i,_,hi,hu⟩ := typed.grade
  obtain ⟨j,_,hj,hv⟩ := typed.entry
  rw [(ord.threshold_iff _ _).mp hu, (ord.threshold_iff _ _).mp hv] at pos
  exact laws.edges (t := fun i => ord.value i.val) (fun i => ord.threshold_value _)
    typed.vertex (typed.light _ (ord.threshold_value 0))
    (i := ⟨i,Nat.lt_succ_of_le hi⟩) (j := ⟨j,Nat.lt_succ_of_le hj⟩) pos r

end VCSimpler.FO.Auxiliary
