module

public import VCSimpler.FO.AuxiliaryLevelOneLife

/-! # Every finite lifetime occurs infinitely often -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {x : M} {i j : ℕ} {A B : Finset M}

variable (L : Laws M)

include L

/-- Each reachable support is a listed edge, including at time zero. -/
theorem Reaches.listed (h : Reaches p x i A) :
    ∃ a, MapClause.Listed (i+1) a (L.order.value 1) ∧ univ.image a = A := by
  cases h with
  | start hx =>
    let a : Fin (width 1) → M := fun _ => x
    have e : MapClause.EdgeAt 1 a (L.order.value 1) := (Rado.edge_iff L x).mp hx
    refine ⟨a,⟨e,(L.typing 1 (fun _ => a) _ _ e).vertex 0,
      (L.toLocalLaws.listed_edges (a := fun _ => a) e 0).1⟩,?_⟩
    ext y
    simp only [mem_image,mem_univ,true_and,mem_singleton]
    exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨Preimages.start 1,eq.symm⟩⟩
  | step _ m =>
    obtain ⟨_,b,d,_,e⟩ := m
    exact ⟨b,target L d,e⟩

/-- Pull the requested endpoint back through just the first `i` maps.
No assumption that the endpoint itself can move is needed. -/
theorem reaches_of_listed (path : MarkedPath p) (i : ℕ)
    (a : Fin (width (i+1)) → M) (ha : MapClause.Listed (i+1) a (L.order.value 1)) :
    ∃ x, Reaches p x i (univ.image a) := by
  induction i with
  | zero =>
    let j := Preimages.start 1
    have eq (k : Fin (width 1)) : k = j := Subsingleton.elim (α := Fin 1) k j
    have hx : Rado.E (a j) := by
      rw [Rado.edge_iff L]
      have ea : (fun _ : Fin (width 1) => a j) = a :=
        funext fun k => congrArg a (eq k).symm
      exact (show MapClause.EdgeAt 1 (fun _ => a j) (L.order.value 1) by rw [ea]; exact ha.1)
    have e : univ.image a = {a j} := by
      ext y
      simp only [mem_image,mem_univ,true_and,mem_singleton]
      exact ⟨fun ⟨k,h⟩ => h.symm.trans (congrArg a (eq k)),fun h => ⟨j,h.symm⟩⟩
    exact ⟨a j,e.symm ▸ Reaches.start hx⟩
  | succ i ih =>
    obtain ⟨b,d⟩ := Preimages.onto L (i+1) _ (L.marks.typed _ _ (path.marked _)) a ha
    obtain ⟨x,r⟩ := ih b (source L d)
    exact ⟨x,r.step ⟨b,a,d,rfl,rfl⟩⟩

theorem reaches_of_edge (path : MarkedPath p)
    (h : A ∈ edgesOn L.toLocalLaws (i+1) A) : ∃ x, Reaches p x i A := by
  obtain ⟨_,a,e,eq⟩ := (mem_edgesOn _).mp h
  rw [← eq]
  exact reaches_of_listed L path i a ⟨e,(L.typing _ (fun _ => a) _ _ e).vertex 0,
    (L.toLocalLaws.listed_edges (a := fun _ => a) e 0).1⟩

/-- On a reachable edge, stopping is exactly the constant-child output
on any listing of that support. -/
theorem Reaches.undefined_iff (path : MarkedPath p) (r : Reaches p x i A)
    (a : Fin (width (i+1)) → M) (ha : univ.image a = A) :
    transfer (i+1) (p (i+1)) a (fun _ => p (i+1)) ↔ DiesAt p x i := by
  constructor
  · intro stop
    refine ⟨A,r,?_⟩
    rintro B m
    obtain ⟨b,_,_,hb⟩ := m.choose_spec
    have d := m.listed L a b ha hb
    obtain ⟨_,eq⟩ := (L.maps _).unique _ _ _ _ stop d.1
    exact d.2 eq
  · rintro ⟨B,s,dead⟩
    obtain ⟨b,hb,eb⟩ := r.listed L
    have h : Function.Injective a := by
      have card : (univ.image a).card = (univ : Finset (Fin (width (i+1)))).card := by
        rw [ha,← eb,card_image_of_injective _ hb.2.2]
      exact fun _ _ h => card_image_iff.mp card (mem_univ _) (mem_univ _) h
    obtain ⟨σ,rfl⟩ := perm_of_image h (eb.trans ha.symm)
    obtain ⟨y,t⟩ := (L.maps _).total _ _ _
      ⟨L.marks.typed _ _ (path.marked _),L.order.threshold_value _,hb.1⟩
    have eq : y = fun _ => p (i+1) := by
      by_contra ne
      exact dead _ ⟨b,y,⟨t,ne⟩,eb.trans (r.unique L s),rfl⟩
    rw [eq] at t
    exact (L.maps _).perm _ _ _ t σ (Equiv.refl _)

/-- S5 supplies infinitely many distinct terminal edges. Distinct endpoints
cannot be reached from the same level-one edge. -/
theorem infinite_diesAt (path : MarkedPath p) (i : ℕ) :
    Set.Infinite {x : M | DiesAt p x i} := by
  intro fin
  have each (x : M) (_ : DiesAt p x i) : Set.Finite {A | Reaches p x i A} :=
    Set.Subsingleton.finite fun _ ha _ hb => ha.unique L hb
  have stop := Blank.infinite_singletons L (i+1) (p (i+1))
    (L.marks.typed _ _ (path.marked _)) ∅
  apply stop
  apply (fin.biUnion each).subset
  rintro A ⟨_,_,_,single,_,_,_,_,dead⟩
  have edge : A ∈ edgesOn L.toLocalLaws (i+1) A := by rw [single]; simp
  obtain ⟨x,r⟩ := reaches_of_edge L path edge
  exact Set.mem_iUnion₂.mpr ⟨x,⟨A,r,dead⟩,r⟩

theorem exists_diesAt (path : MarkedPath p) (i : ℕ) :
    ∃ x : M, Rado.E x ∧ DiesAt p x i := by
  obtain ⟨x,hx⟩ := (infinite_diesAt L path i).nonempty
  exact ⟨x,DiesAt.edge hx,hx⟩

end VCSimpler.FO.Auxiliary.Survival
