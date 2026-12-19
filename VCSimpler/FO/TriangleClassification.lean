module

public import VCSimpler.FO.TriangleGeneric
public import VCSimpler.FO.TriangleIsomorphism
import Mathlib.Data.Fin.Tuple.Basic

/-! # Which center relations can be read and lifted

T2 queries a table only on tuples of distinct centers. Repeated arguments
are handled by the choice of test length, before padding with new centers.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : Tests V} {Q : Tests W} {k r : ℕ}

theorem Owner.map (F : G ↪g H) {v : V} (h : Owner G v) : Owner H (F v) := by
  obtain ⟨a,b,c,d,t,u,ca,cb⟩ := h
  refine ⟨F a,F b,F c,F d,?_,?_,F.injective.ne ca,F.injective.ne cb⟩
  · simpa only [Tri, F.map_rel_iff] using t
  · simpa only [Tri, F.map_rel_iff] using u

theorem Pattern.map (F : G ↪g H) {c a b : Fin k → V} (h : Pattern G c a b) :
    Pattern H (F ∘ c) (F ∘ a) (F ∘ b) := by
  refine ⟨F.injective.comp h.1, fun i => ⟨(h.2.1 i).1.map F,?_⟩,?_⟩
  · simp only [Function.comp_apply, Tri, F.map_rel_iff]
    exact (h.2.1 i).2
  · intro i j ne
    simpa only [Links, Function.comp_apply, Set.mem_ofPred_eq, F.map_rel_iff] using h.2.2 i j ne

/-- Applies equally to the lengths coding a relation and its negation. -/
theorem map_test (L : Laws G) (ext : T3 G P) (sound : Sound H Q)
    (F : G ↪g H) (hk : 6 ≤ k) (c : Fin k → V)
    (inj : Function.Injective c) (own : ∀ i, Owner G (c i)) (ok : P k c) :
    Q k (F ∘ c) := by
  obtain ⟨a,b,h⟩ := ext.complete L k hk c inj own ok
  exact sound k hk _ _ _ (h.map F)

private theorem pad (inf : {x | Owner G x}.Infinite) (v : Fin r → V)
    (inj : Function.Injective v) (own : ∀ i, Owner G (v i)) (hr : r ≤ k) :
    ∃ c : Fin k → V, Function.Injective c ∧ (∀ i, Owner G (c i)) ∧ c ∘ Fin.castLE hr = v := by
  induction k, hr using Nat.le_induction with
  | base => exact ⟨v,inj,own,rfl⟩
  | succ k h ih =>
    obtain ⟨c,ci,co,rfl⟩ := ih
    obtain ⟨x,hx,new⟩ := inf.exists_notMem_finite (Set.finite_range c)
    refine ⟨Fin.snoc c x,Fin.snoc_injective_iff.mpr ⟨ci,new⟩,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hx
      | cast j => simpa using co j
    · funext i
      change (Fin.snoc c x : Fin (k+1) → V) (Fin.castLE h i).castSucc = c (Fin.castLE h i)
      exact Fin.snoc_castSucc (α := fun _ : Fin (k+1) => V) (p := c) (x := x) (i := Fin.castLE h i)

/-- For a table determined by its first r positions the existential adjacency
formula is equivalent to the prescribed literal on distinct arguments. -/
theorem realize_literal (L : Laws G) (sound : Sound G P) (ext : T3 G P)
    (inf : {x | Owner G x}.Infinite) (hk : 6 ≤ k) (hr : r ≤ k)
    (A : (Fin r → V) → Prop)
    (code : ∀ c : Fin k → V, Function.Injective c → (∀ i, Owner G (c i)) →
      (P k c ↔ A (c ∘ Fin.castLE hr)))
    (v : Fin r → V) (inj : Function.Injective v) (own : ∀ i, Owner G (v i)) :
    letI := model G
    (test hr).Realize v ↔ A v := by
  let := model G
  rw [realize_test]
  constructor
  · rintro ⟨c,a,b,h,hv⟩
    rw [← show c ∘ Fin.castLE hr = v from funext hv]
    exact (code c h.1 fun i => (h.2.1 i).1).mp (sound k hk _ _ _ h)
  · intro av
    obtain ⟨c,ci,co,e⟩ := pad inf v inj own hr
    obtain ⟨a,b,h⟩ := ext.complete L k hk c ci co ((code c ci co).mpr (e.symm ▸ av))
    exact ⟨c,a,b,h,congrFun e⟩

/-- Values on lists with repetitions never constrain a triangle diagram. -/
def active (P : Tests V) : Tests V := fun _ c => Function.Injective c ∧ P _ c

theorem Sound.active {P : Tests V} (h : Sound G P) : Sound G (TriangleGraph.active P) :=
  fun k hk c a b pat => ⟨pat.1, h k hk c a b pat⟩

theorem T3.active {P : Tests V} (h : T3 G P) : T3 G (TriangleGraph.active P) := by
  intro o ho D A B f cl sa sb ia ib dis old ok
  exact h o ho D A B f cl sa sb ia ib dis old fun k hk i c new => (ok k hk i c new).2

def centers (F : G ≃g H) : {x // Owner G x} ≃ {x // Owner H x} where
  toFun x := ⟨F x.val,x.property.map F.toEmbedding⟩
  invFun y := ⟨F.symm y.val,y.property.map F.symm.toEmbedding⟩
  left_inv _ := Subtype.ext (F.symm_apply_apply _)
  right_inv _ := Subtype.ext (F.apply_symm_apply _)

theorem iso_iff [Countable V] [Countable W] (L : Laws G) (M : Laws H)
    (sG : Sound G P) (sH : Sound H Q) (tG : T3 G P) (tH : T3 H Q) :
    Nonempty (G ≃g H) ↔
      ∃ e : {x // Owner G x} ≃ {y // Owner H y}, Respects (active P) (active Q) e := by
  constructor
  · rintro ⟨F⟩
    refine ⟨centers F, ?_⟩
    intro k hk c d eq
    have own (i) := (eq i).choose
    have fc : F ∘ c = d := funext fun i => (eq i).choose_spec
    subst d
    constructor
    · rintro ⟨inj,ok⟩
      exact ⟨F.injective.comp inj,map_test L tG sH F.toEmbedding hk c inj own ok⟩
    · rintro ⟨inj,ok⟩
      have g := map_test M tH sG F.symm.toEmbedding hk _ inj
        (fun i => (own i).map F.toEmbedding) ok
      have e : F.symm.toEmbedding ∘ (F ∘ c) = c := funext fun _ => F.symm_apply_apply _
      exact ⟨fun _ _ h => inj (congrArg F h),e ▸ g⟩
  · rintro ⟨e,he⟩
    obtain ⟨F,_⟩ := lift_iso L M sG.active sH.active tG.active tH.active he
    exact ⟨F⟩

end VCSimpler.FO.TriangleGraph
