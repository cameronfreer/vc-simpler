module

public import VCSimpler.FO.FaceStageData
import VCSimpler.FO.AuxiliaryUnmarked

/-! # Maximal stages satisfy all of S5

If a request has no witness, its reserved address is free. Add the
one-point extension there and give the point a birth ordinal strictly
above all earlier ones. The larger stage cannot embed back preserving
addresses. This works for requests at any finite height.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FacePool.Levels
open scoped Classical
noncomputable section

variable {A : Type} [lang.Structure A] {p : ℕ → A} {slot : Job (A ⊕ A) ↪ A}

namespace Tower

variable (T : Tower p slot) {J : Type}

private theorem occurs {n : ℕ} {I U X : Type} [Finite I] [Finite U] [Finite X]
    (maximal : IsMax T)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (tags : ∀ i [NeZero i], Tags i (p i) Set.univ J)
    (q : ExtensionRequest I U X) (e : U ⊕ X ≃ Fin n)
    (legal : q.Legal MapBlockLaws) (u : U → T.M) (x : X → T.M)
    (ord : q.Ordered u) (sorts : ∀ i, InSort (q.sort (.inl i)) (x i))
    (m : q.root.Matches (Sum.elim (u ∘ q.old) x)) :
    Sum.inr (slot (Job.request q e u x T.addr)) ∈ Set.range T.addr := by
  by_contra fresh
  have maps (i : ℕ) [NeZero i] := (T.laws (i+1)).maps i (Nat.lt_succ_self _)
  let tag (i : ℕ) [NeZero i] :=
    ((tags i).extend_univ T.seed (old _) T.ord (maps i)).some
  obtain ⟨S,D,B⟩ := FixedOrder.step T.ord T.laws T.birth tag legal ord sorts m
  let f : T.M ↪[lang] Option T.M :=
    { toEmbedding := ⟨some,D.inj⟩
      map_fun' := fun {_} r => nomatch r
      map_rel' := D.left }
  obtain ⟨addr,used,pres,hit⟩ := T.used.extend q e u x f (fun _ => rfl) D.right fresh
  let seed := f.comp T.seed
  have image : (some '' Set.range T.seed : Set (Option T.M)) = Set.range seed := by
    rw [← Set.range_comp]
    rfl
  rw [image] at B
  choose birth keep _ using B
  let d : Option T.M → Ordinal.{0} := fun a => a.elim (⨆ x, T.d x + 1) T.d
  have ran : Set.range f = {y | y ≠ none} := by
    change Set.range (some : T.M → Option T.M) = _
    ext y
    cases y <;> simp
  have down : Descends (seed ∘ p) (Set.range seed) d := by
    rw [← image]
    exact T.down.one_point f ran (fun _ => rfl) (fun a => Ordinal.lt_iSup_add_one T.d a)
      T.ord D.ord maps (fun i _ => (D.laws (i+1)).maps i (Nat.lt_succ_self _))
  let next : Tower p slot := {
    M := Option T.M
    addr := addr
    seed := seed
    fixed := fun a => (pres _).trans (T.fixed a)
    ord := D.ord
    orders := by
      intro y hy
      obtain ⟨z,rfl⟩ := D.orders y hy
      have hz : InOrder z := (Construction.map_unary f SortTag.order.symbol z).mp hy
      obtain ⟨a,rfl⟩ := T.orders z hz
      exact ⟨a,rfl⟩
    laws := D.laws
    birth := birth
    d := d
    down := down
    used := used }
  have le : T ≤ next := ⟨f,pres,fun _ => rfl,fun i => keep (i+1)⟩
  obtain ⟨back,hb,_⟩ := maximal le
  exact fresh ⟨back none,(hb _).trans hit⟩

theorem extension (maximal : IsMax T)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (tags : ∀ i [NeZero i], Tags i (p i) Set.univ J)
    (I U X : Type) [Finite I] [Finite U] [Finite X]
    (q : ExtensionRequest I U X) (legal : q.Legal MapBlockLaws) : q.Holds T.M := by
  intro u x ord sorts m
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (U ⊕ X)
  exact T.used.realize_of_mem q e u x legal (T.occurs maximal old tags q e legal u x ord sorts m)

end Tower
end
end VCSimpler.FO.Auxiliary.FaceWeight
