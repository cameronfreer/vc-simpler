module

public import VCSimpler.FO.AuxiliaryPrimeEmbeddingOrbit
import Mathlib.Order.CountableDenseLinearOrder

/-! # Patching a reduct automorphism on finitely many upper bounds

The upper bounds strictly above some other upper bound form a final
segment without endpoints. Extend the prescribed finite map there and
retain the threshold isomorphism from the reduct on its complement.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEmbedding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

open Order Order.PartialIso in
/-- Start Cantor's back-and-forth construction with the given finite graph. -/
private theorem extend_finite {α : Type} [LinearOrder α] [Countable α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    {D : Set α} (fin : D.Finite) (f : D → α) (inc : StrictMono f) :
    ∃ e : α ≃o α, ∀ x : D, e x.val = f x := by
  classical
  rcases isEmpty_or_nonempty α with empty | inhabited
  · exact ⟨OrderIso.refl _,fun x => (empty.false x.val).elim⟩
  let _ := fin.fintype
  have valInc : StrictMono (Subtype.val : D → α) := fun _ _ h => h
  let start : PartialIso α α := ⟨Finset.univ.image (fun x : D => (x.val,f x)), by
    intro p hp q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hq
    exact (valInc.cmp_map_eq x y).trans (inc.cmp_map_eq x y).symm⟩
  cases nonempty_encodable α
  let C : α ⊕ α → Cofinal (PartialIso α α) := Sum.elim (definedAtLeft α) (definedAtRight α)
  let I := idealOfCofinals start C
  let F a := funOfIdeal a I (cofinal_meets_idealOfCofinals start C (Sum.inl a))
  let G b := invOfIdeal b I (cofinal_meets_idealOfCofinals start C (Sum.inr b))
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val) ?_,?_⟩
  · intro a b
    obtain ⟨u,hu,ha⟩ := (F a).property
    obtain ⟨v,hv,hb⟩ := (G b).property
    obtain ⟨w,_,uw,vw⟩ := I.directed _ hu _ hv
    exact w.property (a,_) (uw ha) (_,b) (vw hb)
  · intro x
    obtain ⟨u,hu,hx⟩ := (F x.val).property
    obtain ⟨w,_,uw,sw⟩ := I.directed _ hu start (mem_idealOfCofinals start C)
    have mem : (x.val,f x) ∈ start.val := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    exact (eq_iff_eq_of_cmp_eq_cmp (w.property _ (uw hx) _ (sw mem))).mp rfl

/-- Replace the action on an invariant final segment. -/
private theorem patch_final {α : Type} [LinearOrder α] {T : Set α}
    (up : ∀ {x y : α}, x ∈ T → x ≤ y → y ∈ T)
    (base : α ≃ α) (inc : StrictMono base) (mem : ∀ x, base x ∈ T ↔ x ∈ T)
    (e : T ≃o T) :
    ∃ u : α ≃o α, (∀ x, x ∉ T → u x = base x) ∧ ∀ x : T, u x.val = (e x).val := by
  classical
  let u (x : α) := if hx : x ∈ T then (e ⟨x,hx⟩).val else base x
  have inside (x : α) (hx : x ∈ T) : u x = (e ⟨x,hx⟩).val := dite_eq_left hx
  have outside (x : α) (hx : x ∉ T) : u x = base x := dite_eq_right hx
  have mono : StrictMono u := by
    intro x y lt
    by_cases hx : x ∈ T
    · have hy := up hx lt.le
      rw [inside x hx,inside y hy]
      exact e.strictMono (show (⟨x,hx⟩ : T) < ⟨y,hy⟩ from lt)
    rw [outside x hx]
    by_cases hy : y ∈ T
    · rw [inside y hy]
      exact lt_of_not_ge fun le => hx ((mem x).mp (up (e ⟨y,hy⟩).property le))
    rw [outside y hy]
    exact inc lt
  have onto : Function.Surjective u := by
    intro y
    by_cases hy : y ∈ T
    · obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨x.val,(inside _ x.property).trans (congrArg Subtype.val hx)⟩
    obtain ⟨x,rfl⟩ := base.surjective y
    exact ⟨x,outside x (mt (mem x).mpr hy)⟩
  exact ⟨mono.orderIsoOfSurjective u onto,outside,fun x => inside _ x.property⟩

variable {M : Type} [lang.Structure M]

/-- Keep the reduct action below the last retained threshold and on the
prescribed order points, including upper bounds. A least upper bound, if
present, must be fixed by the reduct action. -/
theorem through_patch_upper [Countable M] {o : OrderLaws M} {k : ℕ} {g : M ≃ M}
    (hg : Through k g) (F : Set M) (fin : F.Finite)
    (fix : ∀ a, o.Upper a → (∀ x, o.Upper x → ¬ Below x a) → g a = a)
    (compat : ∀ a ∈ F, InOrder a →
      (Below a (o.value k) ∨ (o.Upper a ∧ o.Upper (g a)))) :
    ∃ e : ThresholdIso o o,
      (∀ x : OrderPoint M, Below x.val (o.value k) → (e.toEquiv x).val = g x.val) ∧
      (∀ x : OrderPoint M, x.val ∈ F → (e.toEquiv x).val = g x.val) := by
  classical
  let := o.asLinearOrder
  obtain ⟨dense,_,noMax,_⟩ := o.orderProperties
  obtain ⟨base,below⟩ := hg.patch o
  let T := {x : OrderPoint M | ∃ y : OrderPoint M, o.Upper y.val ∧ y < x}
  have up {x y : OrderPoint M} (hx : x ∈ T) (le : x ≤ y) : y ∈ T := by
    obtain ⟨z,hz,lt⟩ := hx
    exact ⟨z,hz,lt.trans_le le⟩
  have upper {x : OrderPoint M} (hx : x ∈ T) : o.Upper x.val := by
    obtain ⟨y,hy,lt⟩ := hx
    exact ⟨x.property,fun i h => hy.2 i (o.trans _ _ _ lt h)⟩
  have invariant (x : OrderPoint M) : base.toEquiv x ∈ T ↔ x ∈ T := by
    constructor
    · rintro ⟨y,hy,lt⟩
      obtain ⟨z,rfl⟩ := base.toEquiv.surjective y
      exact ⟨z,(base.upper_iff z).mp hy,(base.below_iff z x).mp lt⟩
    · rintro ⟨y,hy,lt⟩
      exact ⟨_,(base.upper_iff y).mpr hy,(base.below_iff y x).mpr lt⟩
  let _ : DenselyOrdered T := ⟨by
    intro x y lt
    obtain ⟨z,xz,zy⟩ := exists_between (show x.val < y.val from lt)
    exact ⟨⟨z,up x.property xz.le⟩,xz,zy⟩⟩
  let _ : NoMaxOrder T := ⟨by
    intro x
    obtain ⟨y,xy⟩ := exists_gt x.val
    exact ⟨⟨y,up x.property xy.le⟩,xy⟩⟩
  let _ : NoMinOrder T := ⟨by
    intro x
    obtain ⟨y,hy,lt⟩ := x.property
    obtain ⟨z,yz,zx⟩ := exists_between lt
    exact ⟨⟨z,y,hy,yz⟩,zx⟩⟩
  let D := {x : T | x.val.val ∈ F}
  have inj : Function.Injective (fun x : T => x.val.val) :=
    fun _ _ eq => Subtype.ext (Subtype.ext eq)
  have fd : D.Finite := fin.preimage inj.injOn
  -- The only upper bound outside T could be the least one. Injectivity
  -- and the fixed-point hypothesis exclude it as an image of a point in T.
  have image (x : D) : ∃ y : T, y.val.val = g x.val.val.val := by
    let a := x.val.val
    have ha : a ∈ T := x.val.property
    have hu := ((compat a.val x.property a.property).resolve_left ((upper ha).2 k)).2
    refine ⟨⟨⟨g a.val,hu.1⟩,?_⟩,rfl⟩
    by_contra out
    have eq := g.injective (fix _ hu (fun y hy lt => out ⟨⟨y,hy.1⟩,hy,lt⟩))
    have same : (⟨g a.val,hu.1⟩ : OrderPoint M) = a := Subtype.ext eq
    exact out (same.symm ▸ ha)
  choose f hf using image
  have mono : StrictMono f := by
    intro x y lt
    change Below (f x).val.val (f y).val.val
    rw [hf,hf]
    have preserves (a b : M) : Below (g a) (g b) ↔ Below a b := by
      unfold Below
      rw [← show g ∘ ![a,b] = ![g a,g b] by funext i; fin_cases i <;> rfl]
      exact hg ltSymbol (Nat.zero_le _) _
    exact (preserves _ _).mpr lt
  obtain ⟨e,he⟩ := extend_finite fd f mono
  obtain ⟨u,off,onTail⟩ := patch_final up base.toEquiv
    (fun x y lt => (base.below_iff x y).mpr lt) invariant e
  have points (i) : u (o.point i) = o.point i := by
    have out : o.point i ∉ T := fun hx =>
      (upper hx).2 (i+1) (o.value_lt (Nat.lt_succ_self i))
    exact (off _ out).trans (base.map_point i)
  have low (x : OrderPoint M) (lt : Below x.val (o.value k)) : (u x).val = g x.val := by
    rw [off x (fun hx => (upper hx).2 k lt)]
    exact below x lt
  refine ⟨⟨u.toEquiv,fun _ _ => u.lt_iff_lt,points⟩,low,?_⟩
  intro x hx
  change (u x).val = g x.val
  by_cases xt : x ∈ T
  · let z : D := ⟨⟨x,xt⟩,hx⟩
    exact (congrArg Subtype.val (onTail z.val)).trans
      ((congrArg (fun y : T => y.val.val) (he z)).trans (hf z))
  rcases compat _ hx x.property with lt | ⟨hu,_⟩
  · exact low x lt
  have fixed : base.toEquiv x = x := le_antisymm
    (le_of_not_gt fun lt => xt ((invariant x).mp ⟨x,hu,lt⟩))
    (le_of_not_gt fun lt => xt ⟨_,(base.upper_iff x).mpr hu,lt⟩)
  rw [off x xt,fixed]
  exact (fix _ hu (fun y hy lt => xt ⟨⟨y,hy.1⟩,hy,lt⟩)).symm

end VCSimpler.FO.Auxiliary.PrimeEmbedding
