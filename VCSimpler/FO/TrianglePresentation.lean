module

public import VCSimpler.FO.TriangleClassification

/-! # Triangle presentations over a specified domain

The graph may have any vertex type. A map from the given domain labels
its centers. Only tuples of distinct centers can carry a test.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {X Y V W : Type} {P : Tests X} {Q : Tests Y}
  {G : SimpleGraph V} {H : SimpleGraph W} {u : X → V} {v : Y → W}

def onCenters (u : X → V) (P : Tests X) : Tests V :=
  fun k d => ∃ c, u ∘ c = d ∧ P k c

theorem onCenters_iff (hu : Function.Injective u) {k} {c : Fin k → X} :
    onCenters u P k (u ∘ c) ↔ P k c := by
  constructor
  · rintro ⟨d,e,h⟩
    have : d = c := funext fun i => hu (congrFun e i)
    exact this ▸ h
  · exact fun h => ⟨_,rfl,h⟩

structure Presents (G : SimpleGraph V) (u : X → V) (P : Tests X) : Prop where
  laws : Laws G
  inj : Function.Injective u
  owner : ∀ a, Owner G a ↔ ∃ x, a = u x
  sound : Sound G (onCenters u P)
  ext : T3 G (onCenters u P)

namespace Presents

theorem exists_graph [Countable X] [Nonempty X] (P : Tests X) :
    ∃ G : SimpleGraph (Frame.Vertex X), Presents G Sum.inl P := by
  obtain ⟨G,l,o,s,_,t⟩ := Frame.realize (X := X) (onCenters Sum.inl P)
  exact ⟨G,l,Sum.inl_injective,o,s,t⟩

variable (p : Presents G u P) (q : Presents H v Q)
include p

theorem owns (x : X) : Owner G (u x) := (p.owner _).mpr ⟨_,rfl⟩

noncomputable def center : X ≃ {a // Owner G a} :=
  Equiv.ofBijective (fun x => ⟨u x,p.owns x⟩) ⟨
    fun _ _ h => p.inj (congrArg Subtype.val h), by
      rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := (p.owner a).mp ha
      exact ⟨x,rfl⟩⟩

theorem read [Infinite X] {r k : ℕ} (hk : 6 ≤ k) (hr : r ≤ k)
    (R : (Fin r → X) → Prop)
    (code : ∀ c, P k c ↔ R (c ∘ Fin.castLE hr))
    (b : Fin r → X) (inj : Function.Injective b) :
    letI := model G
    (test hr).Realize (u ∘ b) ↔ R b := by
  let := model G
  have inf : {a | Owner G a}.Infinite := by
    apply (Set.infinite_range_of_injective p.inj).mono
    rintro _ ⟨x,rfl⟩
    exact p.owns x
  let A : (Fin r → V) → Prop := fun d => ∃ c, u ∘ c = d ∧ R c
  have eq : ∀ c : Fin k → V, Function.Injective c → (∀ i, Owner G (c i)) →
      (onCenters u P k c ↔ A (c ∘ Fin.castLE hr)) := by
    intro c _ oc
    choose d hd using fun i => (p.owner (c i)).mp (oc i)
    have e : c = u ∘ d := funext hd
    rw [e, onCenters_iff p.inj, code]
    constructor
    · exact fun h => ⟨_, rfl, h⟩
    · rintro ⟨a,h,ha⟩
      have he : a = d ∘ Fin.castLE hr := funext fun i => p.inj (congrFun h i)
      exact he ▸ ha
  rw [realize_literal p.laws p.sound p.ext inf hk hr A eq _ (p.inj.comp inj) (fun i => p.owns _)]
  constructor
  · rintro ⟨a,h,ha⟩
    have he : a = b := funext fun i => p.inj (congrFun h i)
    exact he ▸ ha
  · exact fun h => ⟨_,rfl,h⟩

include q

/-- Every graph embedding sends centers to centers and preserves true tests. -/
theorem descend (F : G ↪g H) :
    ∃ f : X ↪ Y, F ∘ u = v ∘ f ∧
      ∀ k, 6 ≤ k → ∀ c, Function.Injective c → P k c → Q k (f ∘ c) := by
  choose f eq using fun x => (q.owner _).mp ((p.owns x).map F)
  have inj : Function.Injective f := by
    intro a b h
    exact p.inj (F.injective ((eq a).trans ((congrArg v h).trans (eq b).symm)))
  refine ⟨⟨f,inj⟩,funext eq,?_⟩
  intro k hk c ci ok
  have h := map_test p.laws p.ext q.sound F hk (u ∘ c) (p.inj.comp ci)
    (fun _ => p.owns _) ((onCenters_iff p.inj).mpr ok)
  have e : F ∘ (u ∘ c) = v ∘ (f ∘ c) := funext fun i => eq (c i)
  rw [e,onCenters_iff q.inj] at h
  exact h

theorem lift [Countable V] [Countable W] (e : X ≃ Y)
    (pres : ∀ k, 6 ≤ k → ∀ c, Function.Injective c → (P k c ↔ Q k (e ∘ c))) :
    ∃ F : G ≃g H, ∀ x, F (u x) = v (e x) := by
  let E := p.center.symm.trans (e.trans q.center)
  have eq (x) : (E (p.center x)).val = v (e x) := by
    change (q.center (e (p.center.symm (p.center x)))).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  have respects : Respects (active (onCenters u P)) (active (onCenters v Q)) E := by
    intro k hk c d h
    choose a ha using fun i => (p.owner _).mp (h i).choose
    have cd : d = v ∘ (e ∘ a) := by
      funext i
      have he : (⟨c i,(h i).choose⟩ : {x // Owner G x}) = p.center (a i) :=
        Subtype.ext (ha i)
      exact (h i).choose_spec.symm.trans ((congrArg (fun z => (E z).val) he).trans (eq (a i)))
    rw [show c = u ∘ a from funext ha, cd]
    unfold active
    rw [onCenters_iff p.inj,onCenters_iff q.inj]
    constructor
    · rintro ⟨ci,t⟩
      have ai : Function.Injective a := fun _ _ h => ci (congrArg u h)
      exact ⟨q.inj.comp (e.injective.comp ai),(pres _ hk _ ai).mp t⟩
    · rintro ⟨di,t⟩
      have ai : Function.Injective a := fun _ _ h => di (congrArg (v ∘ e) h)
      exact ⟨p.inj.comp ai,(pres _ hk _ ai).mpr t⟩
  obtain ⟨F,h⟩ := lift_iso p.laws q.laws p.sound.active q.sound.active
    p.ext.active q.ext.active respects
  exact ⟨F, fun x => (h _ (p.owns x)).trans (eq x)⟩

end Presents

end VCSimpler.FO.TriangleGraph
