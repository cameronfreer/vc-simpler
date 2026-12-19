module

public import VCSimpler.FO.AuxiliaryPrimeEmbeddingGraph

/-! # Completing finite subsets to finite T1 graphs -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

variable {V : Type} {G : SimpleGraph V}

private def CompleteStars (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, (Owner G x → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    Tri G x a b ∧ Tri G x c d ∧ c ≠ a ∧ c ≠ b) ∧
    (¬ Owner G x → ∃ o ∈ S, ∃ y ∈ S, Owner G o ∧ Tri G o x y)

private theorem cluster (L : Laws G) (x : V) : ∃ S : Set V, S.Finite ∧ x ∈ S ∧ CompleteStars G S := by
  have anchor : ∃ o u v, Owner G o ∧ Tri G o u v ∧ (x = o ∨ x = u) := by
    by_cases hx : Owner G x
    · obtain ⟨u,v,t⟩ := L.cover x
      exact ⟨x,u,v,hx,t,.inl rfl⟩
    obtain ⟨o,v,ho,t⟩ := (tip_iff L _).mpr hx
    exact ⟨o,x,v,ho,t,.inr rfl⟩
  obtain ⟨o,u,v,ho,t,hx⟩ := anchor
  obtain ⟨a,b,c,d,r,s,ca,cb⟩ := ho
  have ho : Owner G o := ⟨a,b,c,d,r,s,ca,cb⟩
  let S : Set V := {o,u,v,a,b,c,d}
  refine ⟨S,by simp [S],by rcases hx with rfl | rfl <;> simp [S],?_⟩
  have pair {w z : V} (e : Tri G o w z) (hz : z ∈ S) :
      (Owner G w → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
        Tri G w a b ∧ Tri G w c d ∧ c ≠ a ∧ c ≠ b) ∧
      (¬ Owner G w → ∃ p ∈ S, ∃ y ∈ S, Owner G p ∧ Tri G p w y) :=
    ⟨fun h => ((L.unique e).2 ho h).elim,fun _ => ⟨o,by simp [S],z,hz,ho,e⟩⟩
  intro w hw
  simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun _ => ⟨a,by simp [S],b,by simp [S],c,by simp [S],d,by simp [S],r,s,ca,cb⟩,
      fun h => (h ho).elim⟩
  · exact pair t (by simp [S])
  · exact pair t.flip (by simp [S])
  · exact pair r (by simp [S])
  · exact pair r.flip (by simp [S])
  · exact pair s (by simp [S])
  · exact pair s.flip (by simp [S])

private theorem induced (L : Laws G) {S : Set V} (cl : CompleteStars G S) : Laws (G.induce S) := by
  have own (x : S) : Owner (G.induce S) x ↔ Owner G x.val := by
    refine ⟨fun h => h.map (SimpleGraph.Embedding.induce S),fun h => ?_⟩
    obtain ⟨a,ha,b,hb,c,hc,d,hd,r,s,ca,cb⟩ := (cl _ x.property).1 h
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,r,s,fun e => ca (congrArg Subtype.val e),
      fun e => cb (congrArg Subtype.val e)⟩
  constructor
  · intro x
    by_cases hx : Owner G x.val
    · obtain ⟨a,b,_,_,t,_⟩ := (own x).mpr hx
      exact ⟨a,b,t⟩
    obtain ⟨o,ho,y,hy,_,t⟩ := (cl _ x.property).2 hx
    exact ⟨⟨o,ho⟩,⟨y,hy⟩,t.swap⟩
  · intro x y z t
    simp only [own]
    exact L.unique (show Tri G x.val y.val z.val from t)
  · intro o x ho e
    have h := (own o).mp ho
    have a : G.Adj o.val x.val := e
    obtain ⟨p,_,y,hy,hp,t⟩ := (cl _ x.property).2 ((tip_iff L _).mp (owner_neighbor L h a))
    obtain rfl := owner_unique L h hp a t.1
    exact ⟨⟨y,hy⟩,t⟩

/-- Supply missing partners and owners, and two triangles at each owner. -/
theorem Laws.finite_completion (L : Laws G) {D : Set V} (fin : D.Finite) :
    ∃ S : Set V, S.Finite ∧ D ⊆ S ∧ Laws (G.induce S) := by
  choose U f mem cl using cluster L
  refine ⟨⋃ x ∈ D, U x,fin.biUnion (fun x _ => f x),
    fun x hx => Set.mem_biUnion hx (mem x),induced L ?_⟩
  intro y hy
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp hy
  have sub : U x ⊆ ⋃ z ∈ D, U z := fun _ a => Set.mem_biUnion hx a
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,c,hc,d,hd,t⟩ := (cl x _ hy).1 h
    exact ⟨a,sub ha,b,sub hb,c,sub hc,d,sub hd,t⟩
  · intro h
    obtain ⟨o,ho,z,hz,t⟩ := (cl x _ hy).2 h
    exact ⟨o,sub ho,z,sub hz,t⟩

end VCSimpler.FO.TriangleGraph
