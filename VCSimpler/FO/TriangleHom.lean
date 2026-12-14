module

public import VCSimpler.FO.AuxiliaryAxioms
public import VCSimpler.FO.TriangleElementary

/-! # Homomorphisms between triangle models

A homomorphism on the Henson graph of tips reflects adjacency in any
target where an edge has at most one common neighbor. Otherwise a
five-cycle would map into the neighborhood of a single vertex. Once the
tips embed, their matching edges distinguish the centers.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge belongs to at most one triangle, even when neither endpoint
is a center. -/
theorem Laws.edge_unique (l : Laws G) ⦃x y a b : V⦄
    (s : Tri G x y a) (t : Tri G x y b) : a = b := by
  by_cases hx : Owner G x
  · exact (fibre_matching l hx s.1).unique s.2 t.2
  exact ((tip_triangle l ((tip_iff l _).mpr hx) s t.flip).resolve_left t.2.2.ne').symm

namespace HensonExtension

variable (ext : HensonExtension G Set.univ)
    (uniq : ∀ ⦃x y a b⦄, Tri H x y a → Tri H x y b → a = b) (f : G →g H)

private theorem pair_independent {x y : V} (h : ¬ G.Adj x y) :
    Independent G {x, y} := by
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.irrefl
  · exact h
  · exact fun e => h e.symm
  · exact G.irrefl

include ext

private theorem request {A B : Set V} (fa : A.Finite) (fb : B.Finite)
    (dis : Disjoint A B) (ind : Independent G A) :
    ∃ x, (x ∉ B ∧ ∀ b ∈ B, ¬ G.Adj x b) ∧ ∀ a ∈ A, G.Adj x a := by
  obtain ⟨x, _, fresh, yes, no⟩ :=
    ext A B fa fb (Set.subset_univ _) (Set.subset_univ _) dis ind
  exact ⟨x, ⟨fun h => fresh (.inr h), no⟩, yes⟩

include uniq f

/-- Outside any finite set and its neighbors, take an edge and a vertex
unrelated to its ends. Two paths of length two from this vertex to the
ends close a five-cycle. Inside a neighborhood each path would identify
its endpoints. -/
private theorem no_cone {B : Set V} (fin : B.Finite) (c : W)
    (cone : ∀ x, (x ∉ B ∧ ∀ b ∈ B, ¬ G.Adj x b) → H.Adj c (f x)) : False := by
  have same (x y : V) (hx : x ∉ B ∧ ∀ b ∈ B, ¬ G.Adj x b)
      (hy : y ∉ B ∧ ∀ b ∈ B, ¬ G.Adj y b) (n : ¬ G.Adj x y) : f x = f y := by
    obtain ⟨w, hw, adj⟩ := request ext ((Set.finite_singleton y).insert x) fin
      (Set.disjoint_left.mpr (by simpa using And.intro hx.1 hy.1)) (pair_independent n)
    exact uniq ⟨cone w hw, cone x hx, f.map_adj (adj x (.inl rfl))⟩
      ⟨cone w hw, cone y hy, f.map_adj (adj y (.inr rfl))⟩
  obtain ⟨a, ha, _⟩ := request ext Set.finite_empty fin (by simp) (fun _ h => h.elim)
  obtain ⟨b, hb, edge⟩ := request ext (Set.finite_singleton a) fin
    (by simpa using ha.1) (by rintro x (rfl : x = a) y (rfl : y = x); exact G.irrefl)
  obtain ⟨z, hz, _⟩ := request ext Set.finite_empty ((fin.insert a).insert b)
    (by simp) (fun _ h => h.elim)
  have hz' : z ∉ B ∧ ∀ t ∈ B, ¬ G.Adj z t :=
    ⟨fun h => hz.1 (.inr (.inr h)), fun t h => hz.2 t (.inr (.inr h))⟩
  exact (f.map_adj (edge a rfl)).ne
    ((same z b hz' hb (hz.2 b (.inl rfl))).symm.trans
      (same z a hz' ha (hz.2 a (.inr (.inl rfl)))))

/-- No homomorphism out of a Henson graph can create an edge in a
target where each edge has at most one common neighbor. -/
theorem hom_adj_iff {x y : V} : H.Adj (f x) (f y) ↔ G.Adj x y := by
  refine ⟨fun xy => ?_, f.map_adj⟩
  by_contra n
  have fin := (Set.finite_singleton y).insert x
  have ind := pair_independent n
  obtain ⟨w, _, adj⟩ := request ext fin Set.finite_empty (by simp) ind
  have t : Tri H (f x) (f y) (f w) :=
    ⟨xy, f.map_adj (adj x (.inl rfl)).symm, f.map_adj (adj y (.inr rfl)).symm⟩
  apply no_cone ext uniq f fin (f w)
  intro z hz
  have ind' : Independent G (insert z {x, y}) := by
    rintro a (rfl | ha) b (rfl | hb)
    · exact G.irrefl
    · exact hz.2 b hb
    · exact fun e => hz.2 a ha e.symm
    · exact ind ha hb
  obtain ⟨u, _, edges⟩ := request ext (fin.insert z) Set.finite_empty (by simp) ind'
  rw [uniq t ⟨xy, f.map_adj (edges x (.inr (.inl rfl))).symm,
    f.map_adj (edges y (.inr (.inr rfl))).symm⟩]
  exact f.map_adj (edges z (.inl rfl))

/-- An additional vertex separates any two distinct vertices. -/
theorem hom_injective : Function.Injective f := by
  intro x y eq
  by_contra ne
  obtain ⟨a, ha, edges⟩ := request ext (Set.finite_singleton x) (Set.finite_singleton y)
    (by simpa using ne) (by rintro u (rfl : u = x) v (rfl : v = u); exact G.irrefl)
  apply ha.2 y rfl
  apply (hom_adj_iff ext uniq f).mp
  rw [← eq]
  exact f.map_adj (edges x rfl)

end HensonExtension

end VCSimpler.FO.TriangleGraph

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The source uses the Henson extension property and cross edges between
parts. The target needs only the local triangle axioms T1. -/
theorem HensonPartition.hom_induced (p : HensonPartition G)
    (g : TriangleGraph.Laws G) (h : TriangleGraph.Laws H) (f : G →g H) :
    Function.Injective f ∧ ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := by
  let t : tipGraph G →g H := ⟨fun x => f x.val, fun {_ _} e => f.map_adj e⟩
  have inj {x y : V} (hx : Tip G x) (hy : Tip G y) (eq : f x = f y) : x = y :=
    congrArg Subtype.val (p.extension.hom_injective h.edge_unique t
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) eq)
  have tri {o x y : V} (s : Tri G o x y) : Tri H (f o) (f x) (f y) :=
    ⟨f.map_adj s.1, f.map_adj s.2.1, f.map_adj s.2.2⟩
  have center {o : V} (ho : Owner G o) : Owner H (f o) := by
    have tip {x : V} (e : G.Adj o x) := owner_neighbor g ho e
    obtain ⟨a, b, c, d, s, r, ca, cb⟩ := ho
    exact ⟨_, _, _, _, tri s, tri r, fun e => ca (inj (tip r.1) (tip s.1) e),
      fun e => cb (inj (tip r.1) (tip s.2.1) e)⟩
  have tip {x : V} (hx : Tip G x) : Tip H (f x) := by
    obtain ⟨o, y, ho, s⟩ := hx
    exact ⟨_, _, center ho, tri s⟩
  have centers {o q : V} (ho : Owner G o) (hq : Owner G q) (eq : f o = f q) : o = q := by
    by_contra ne
    obtain ⟨x, y, s⟩ := g.cover o
    let a : {x // Tip G x} := ⟨x, owner_neighbor g ho s.1⟩
    have outside : a ∉ tipPart G ⟨q, hq⟩ := fun e => ne (owner_unique g hq ho e s.1)
    obtain ⟨z, qz, xz⟩ := (p.cross ⟨q, hq⟩ a outside).nonempty
    have qz' : G.Adj q z.val := qz
    have yz := h.edge_unique (tri s)
      ⟨f.map_adj s.1, eq.symm ▸ f.map_adj qz', f.map_adj (show G.Adj x z.val from xz)⟩
    have same := inj (owner_neighbor g ho s.2.1) z.property yz
    exact ne (owner_unique g hq ho qz' (same ▸ s.2.1))
  have mixed {o x : V} (ho : Owner G o) (hx : Tip G x) (edge : H.Adj (f o) (f x)) :
      G.Adj o x := by
    obtain ⟨q, ⟨hq, adj⟩, _⟩ := tip_owner g hx
    have eq := owner_unique h (center hq) (center ho) (f.map_adj adj) edge
    exact (centers ho hq eq).symm ▸ adj
  constructor
  · intro x y e
    by_cases hx : Owner G x <;> by_cases hy : Owner G y
    · exact centers hx hy e
    · exact ((tip_iff h _).mp (tip ((p.roles y).mpr hy)) (e ▸ center hx)).elim
    · exact ((tip_iff h _).mp (tip ((p.roles x).mpr hx)) (e.symm ▸ center hy)).elim
    · exact inj ((p.roles x).mpr hx) ((p.roles y).mpr hy) e
  · intro x y
    refine ⟨fun edge => ?_, f.map_adj⟩
    by_cases hx : Owner G x <;> by_cases hy : Owner G y
    · exact (owners_nonadjacent h (center hx) (center hy) edge).elim
    · exact mixed hx ((p.roles y).mpr hy) edge
    · exact (mixed hy ((p.roles x).mpr hx) edge.symm).symm
    · exact (p.extension.hom_adj_iff h.edge_unique t
        (x := ⟨x, (p.roles x).mpr hx⟩) (y := ⟨y, (p.roles y).mpr hy⟩)).mp edge

/-- Every graph homomorphism between concrete models of T is an induced
embedding, in arbitrary cardinality. -/
theorem graph_hom_induced (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    V ⊨ graphTheory → W ⊨ graphTheory →
      Function.Injective f ∧ ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  intro hg hh
  exact (graph_partition G hg).hom_induced ((TriangleGraph.model_iff theory G).mp hg).1
    ((TriangleGraph.model_iff theory H).mp hh).1 f

/-- The embedding has the prescribed homomorphism as underlying function. -/
theorem graph_hom_embedding (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    V ⊨ graphTheory → W ⊨ graphTheory → ∃ F : G ↪g H, ∀ x, F x = f x := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  intro hg hh
  obtain ⟨inj, adj⟩ := graph_hom_induced G H f hg hh
  exact ⟨⟨⟨f, inj⟩, fun {x y} => adj x y⟩, fun _ => rfl⟩

/-- The finite-level hypothesis is precisely the one used by
`theory_modelComplete`. No further assumption on the homomorphism is needed. -/
theorem graph_hom_elementary (levels : FiniteRelationExtensions theory)
    (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    V ⊨ graphTheory → W ⊨ graphTheory →
      ∃ F : V ↪ₑ[HubFormulas.lang] W, ∀ x, F x = f x := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  intro hg hh
  have : V ⊨ TriangleGraph.theory theory := hg
  have : W ⊨ TriangleGraph.theory theory := hh
  have large (X : Theory.ModelType.{0,0,0} theory) [Countable X] : Infinite X :=
    infinite X X.is_model
  have nonempty {U : Type} (K : SimpleGraph U) :
      letI := HubFormulas.model K
      U ⊨ graphTheory → Nonempty U := by
    let := HubFormulas.model K
    intro hk
    obtain ⟨o⟩ := (graph_partition K hk).centers.nonempty
    exact ⟨o.val⟩
  have := nonempty G hg
  have := nonempty H hh
  obtain ⟨F, agree⟩ := graph_hom_embedding G H f hg hh
  let i : V ↪[HubFormulas.lang] W := {
    toEmbedding := F.toEmbedding
    map_fun' := fun {_} a => nomatch a
    map_rel' := by
      intro n R x
      cases R
      exact F.map_rel_iff }
  obtain ⟨e, eq⟩ := theory_modelComplete theory large levels i
  refine ⟨e, fun x => ?_⟩
  change e.toEmbedding x = f x
  rw [eq]
  exact agree x

end VCSimpler.FO.Auxiliary
