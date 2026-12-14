module

public import VCSimpler.FO.AuxiliaryLevelOneLifeExistence

/-! # Automorphisms preserve the lifetime of a level-one edge -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {x : M} {i j : ℕ} {A B : Finset M}

variable {N : Type} [lang.Structure N] [DecidableEq N]

theorem Reaches.map (h : Reaches p x i A) (e : M ≃[lang] N) :
    Reaches (e ∘ p) (e x) i (Transport.mapSet e A) := by
  induction h with
  | start hx =>
    obtain ⟨t,ht,row⟩ := hx
    have h : Rado.E (e x) := ⟨e t,(Transport.unary e (thresholdSymbol 1) t).mpr ht,
      (Transport.row e (fun _ _ => x) t t).mpr row⟩
    rw [Transport.mapSet,map_singleton]
    exact .start h
  | step _ m ih => exact ih.step (Transport.moves e m)

theorem DiesAt.map (h : DiesAt p x i) (e : M ≃[lang] N) :
    DiesAt (e ∘ p) (e x) i := by
  obtain ⟨A,r,stop⟩ := h
  refine ⟨_,r.map e,?_⟩
  intro B m
  have rev := Transport.moves e.symm m
  have eq : Transport.mapSet e.symm (Transport.mapSet e A) = A :=
    e.toEquiv.finsetCongr.symm_apply_apply A
  rw [eq,Function.comp_apply,e.symm_apply_apply] at rev
  exact stop _ rev

theorem diesAt_map_iff (e : M ≃[lang] N) :
    DiesAt (e ∘ p) (e x) i ↔ DiesAt p x i := by
  refine ⟨fun h => ?_,fun h => h.map e⟩
  have back := h.map e.symm
  rwa [show e.symm ∘ e ∘ p = p from funext fun _ => e.symm_apply_apply _,
    e.symm_apply_apply] at back

variable (L : Laws M)

theorem diesAt_aut_iff (co : L.order.Cofinal) (path : MarkedPath p) (e : M ≃[lang] M) :
    DiesAt p (e x) i ↔ DiesAt p x i := by
  have eq := (Transport.path e path).unique path L.order L.nodes L.marks co
  have h : DiesAt (e ∘ p) (e x) i ↔ DiesAt p x i := diesAt_map_iff e
  rwa [eq] at h

theorem DiesAt.same_orbit (co : L.order.Cofinal) (path : MarkedPath p)
    {y : M} (hx : DiesAt p x i) (hy : DiesAt p y j)
    (e : M ≃[lang] M) (he : e x = y) : i = j := by
  subst y
  exact hx.unique L ((diesAt_aut_iff L co path e).mp hy)

/-- The orbit in the full auxiliary structure, with no added path names. -/
def edgeOrbit (x : M) : Set M := Set.range fun e : M ≃[lang] M => e x

def levelOneOrbits (M : Type) [lang.Structure M] : Set (Set M) :=
  edgeOrbit '' {x : M | Rado.E x}

/-- Every lifetime supplies an orbit distinct from all the others. -/
theorem separated_lifetimes (co : L.order.Cofinal) (path : MarkedPath p) :
    ∃ f : ℕ → M, (∀ i, Rado.E (f i) ∧ DiesAt p (f i) i) ∧
      ∀ i j, (∃ e : M ≃[lang] M, e (f i) = f j) ↔ i = j := by
  choose f hf using exists_diesAt L path
  refine ⟨f,hf,?_⟩
  intro i j
  constructor
  · rintro ⟨e,eq⟩
    exact (hf i).2.same_orbit L co path (hf j).2 e eq
  · rintro rfl
    exact ⟨FirstOrder.Language.Equiv.refl lang M,rfl⟩

theorem infinite_levelOneOrbits (co : L.order.Cofinal) (path : MarkedPath p) :
    Set.Infinite (levelOneOrbits M) := by
  obtain ⟨f,hf,sep⟩ := separated_lifetimes L co path
  have inj : Function.Injective (fun i => edgeOrbit (f i)) := by
    intro i j eq
    have mem : f j ∈ edgeOrbit (f i) := by
      rw [show edgeOrbit (f i) = edgeOrbit (f j) from eq]
      exact ⟨FirstOrder.Language.Equiv.refl lang M,rfl⟩
    exact (sep i j).mp mem
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,(hf i).1,rfl⟩

/-- The conclusion in terms of the path-model criterion on the near levels. -/
theorem infinite_orbits_of_near (co : L.order.Cofinal) (allNear : ∀ i, NearLevel M i) :
    Set.Infinite (levelOneOrbits M) := by
  classical
  obtain ⟨_,path,_⟩ := existsUnique_markedPath L.order L.nodes L.marks co allNear
  exact infinite_levelOneOrbits L co path

theorem countably_infinite_levelOneOrbits [Countable M] (co : L.order.Cofinal)
    (path : MarkedPath p) : Nonempty (↥(levelOneOrbits M) ≃ ℕ) := by
  have hc : (levelOneOrbits M).Countable :=
    (Set.to_countable {x : M | Rado.E x}).image edgeOrbit
  have : Countable (levelOneOrbits M) := hc.to_subtype
  have : Infinite (levelOneOrbits M) := (infinite_levelOneOrbits L co path).to_subtype
  let _ := Classical.choice (nonempty_denumerable (levelOneOrbits M))
  exact ⟨Denumerable.eqv _⟩

end VCSimpler.FO.Auxiliary.Survival
