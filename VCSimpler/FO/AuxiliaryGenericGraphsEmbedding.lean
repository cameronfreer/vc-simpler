module

public import VCSimpler.FO.AuxiliaryGenericGraphs
public import VCSimpler.FO.AuxiliaryCutAgreement
public import VCSimpler.FO.AuxiliaryElementary

/-! # One-sided extension of cuts and matched tips -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.GenericGraphs

open FirstOrder FirstOrder.Language Finset
open scoped Classical
open Unsigned.System Unsigned.System.LinearLabels
open TriangleGraph (NatModel)

open CutLift Exceptional TriangleGraph.CutLift

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {s : Unsigned.System X} {t : Unsigned.System Y}

/-- Every matched pair belongs to the graph of the specified system embedding. -/
def Follows (e : Unsigned.System.Embedding s t) (p : BlockMatch s t) : Prop :=
  ∀ ⦃x y⦄, p.rel x y → e x = y

theorem Follows.enlarge {e : Unsigned.System.Embedding s t} {p : BlockMatch s t} (a : Follows e p)
    (U : Finset X) : ∃ q, Follows e q ∧ p ≤ q ∧ U ⊆ univ.map q.left := by
  obtain ⟨C,hC,sub⟩ := s.cover (univ.map p.left ∪ U)
  obtain ⟨f,eq⟩ := exists_enum C
  rw [← eq] at hC sub
  obtain ⟨old,u⟩ := union_subset_iff.mp sub
  let g := f.trans e.toEmbedding
  let q : BlockMatch s t := ⟨_,f,g,hC,fun B => by rw [← map_map]; exact e.part _,
    fun B => by rw [← map_map]; exact e.grade _,
    fun B i => by rw [← map_map]; exact e.row _ _⟩
  refine ⟨q,?_,?_,u⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    rfl
  · intro x y h
    have hx : x ∈ univ.map p.left := by
      obtain ⟨j,hj,_⟩ := h
      exact mem_map.mpr ⟨j,mem_univ _,hj⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp (old hx)
    exact ⟨i,hi,(congrArg e.toEmbedding hi).trans (a h)⟩

/-- A total map of the natural vertices is obtained by requesting vertex
n at step n. The simultaneous relation at the larger stage decides each pair. -/
private theorem limit {G H : SimpleGraph ℕ} {P : Type} (R : P → ℕ → ℕ → Prop)
    (start : P) (step : ∀ p n, ∃ q, R p ≤ R q ∧ ∃ y, R q n y)
    (edges : ∀ p x y a b, R p x y → R p a b → G.Adj x a → H.Adj y b) :
    Nonempty (G →g H) := by
  choose next sub hit using step
  let seq : ℕ → P := Nat.rec start (fun n p => next p n)
  have mono : Monotone (fun n => R (seq n)) :=
    monotone_nat_of_le_succ fun n => sub (seq n) n
  have atStep (x : ℕ) : ∃ y, R (seq (x+1)) x y := hit (seq x) x
  choose f hf using atStep
  refine ⟨⟨f,?_⟩⟩
  intro x a h
  exact edges (seq (max (x+1) (a+1))) _ _ _ _
    (mono (le_max_left _ _) _ _ (hf x)) (mono (le_max_right _ _) _ _ (hf a)) h

variable {G H : SimpleGraph ℕ} [lang.Structure (Center G)] [lang.Structure (Center H)]

theorem liftHom (A : Laws (Center G)) (B : Laws (Center H))
    (g : TriangleGraph.Presents G Subtype.val (TriangleGraph.reports lang (Center G)))
    (k : TriangleGraph.Presents H Subtype.val (TriangleGraph.reports lang (Center H)))
    (h : Strategy (Center G) (Center H) s t)
    (named : ∀ x : Center G, ∃ a, InSort a x)
    (d : ↥(unused (Center G)) ≃ ↥(unused (Center H))) (e : Unsigned.System.Embedding s t) :
    Nonempty (G →g H) := by
  let P := {p : Match (Center G) (Center H) s t // h.good p ∧ Follows e p.block}
  let State := Σ p : P, Tips (p.val.full d)
  let R (a : State) := a.2.combined
  obtain ⟨p,hp,zero⟩ := h.start
  have along : Follows e p.block := by
    rintro _ _ ⟨i,_,_⟩
    exact (Nat.not_lt_zero _ (show i.val < 0 from zero ▸ i.isLt)).elim
  refine limit R ⟨⟨p,hp,along⟩,Tips.empty _⟩ ?_ ?_
  · rintro ⟨⟨p,hp,along⟩,u⟩ x
    obtain ⟨o,go⟩ := u.request g.laws k.laws g.sound k.ext x
    obtain ⟨a,ha⟩ := named o
    have used : o ∉ unused (Center G) := fun bad => bad a ha
    obtain ⟨U,move⟩ := h.forth p hp {o} (by simpa using used)
    obtain ⟨q,aq,le,sub⟩ := along.enlarge U
    obtain ⟨r,hr,pr,rq,hit⟩ := move q le sub
    obtain ⟨b,ob⟩ := hit o (mem_singleton_self _)
    obtain ⟨v,inc,y,xy⟩ := go (Match.full_mono pr) (compatible A B r d) ⟨b,.inl ob⟩
    exact ⟨⟨⟨r,hr,fun _ _ xy => aq (rq xy)⟩,v⟩,inc,y,xy⟩
  · intro z x y a b xy ab
    exact (z.2.atomic g.laws k.laws (compatible A B z.1.val d) xy ab).2.mp

section Transport

variable {Z W : Type} [DecidableEq Z] [DecidableEq W]
  {u : Unsigned.System Z} {v : Unsigned.System W}

/-- Express an embedding of the two prescribed systems in survivor coordinates. -/
def transport (a : Iso s u) (b : Iso v t) (f : Unsigned.System.Embedding u v) :
    Unsigned.System.Embedding s t where
  toEmbedding := (a.toEquiv.toEmbedding.trans f.toEmbedding).trans b.toEquiv.toEmbedding
  part D := by
    have h := (a.part D).trans ((f.part _).trans (b.part _))
    rw [map_map,map_map] at h
    exact h
  grade D := by
    have h := (b.grade _).trans ((f.grade _).trans (a.grade D))
    rw [map_map,map_map] at h
    exact h
  row D x := by
    have h := (b.row _ _).trans ((f.row _ _).trans (a.row D x))
    rw [map_map,map_map] at h
    exact h

end Transport

variable {S T : Unsigned.System ℕ} {U V : NatModel graphTheory}

theorem Realizes.noUnused (a : Realizes U S) : unusedCount U.graph = 0 := by
  let := TriangleGraph.T2.decode lang U.graph
  obtain ⟨named,_⟩ := a
  have h : unused (Center U.graph) = ∅ := by
    ext x
    obtain ⟨s,hs⟩ := named x
    exact iff_of_false (fun u => u s hs) id
  change (unused (Center U.graph)).encard = 0
  rw [h,Set.encard_empty]

theorem Realizes.hom (a : Realizes U S) (b : Realizes V T)
    (f : Unsigned.System.Embedding S T) : Nonempty (U.graph →g V.graph) := by
  let := TriangleGraph.T2.decode lang U.graph
  let := TriangleGraph.T2.decode lang V.graph
  obtain ⟨d⟩ := unused_equiv (M := Center U.graph) (N := Center V.graph)
    (a.noUnused.trans b.noUnused.symm)
  obtain ⟨named,A,c,p,hp,⟨i⟩⟩ := a
  obtain ⟨_,B,k,q,hq,⟨j⟩⟩ := b
  obtain ⟨h⟩ := Concrete.cutExtension A B c k hp hq
  exact liftHom A B (TriangleGraph.decode_model theory U.graph U.satisfies).2
    (TriangleGraph.decode_model theory V.graph V.satisfies).2 h named d
    (transport i (inverse j) f)

theorem Realizes.elementary (a : Realizes U S) (b : Realizes V T)
    (f : Unsigned.System.Embedding S T) :
    Nonempty (@ElementaryEmbedding HubFormulas.lang ℕ ℕ
      (HubFormulas.model U.graph) (HubFormulas.model V.graph)) := by
  obtain ⟨g⟩ := a.hom b f
  obtain ⟨e,_⟩ := elementary_of_hom U.graph V.graph g U.satisfies V.satisfies
  exact ⟨e⟩

variable (J I : Type) [LinearOrder J] [Countable J] [LinearOrder I] [Countable I]

theorem noUnused : unusedCount (graph J).graph = 0 :=
  (realization J).noUnused

theorem systemEmbedding : Nonempty (Unsigned.System.Embedding (limitSystem J) (limitSystem I)) := by
  obtain ⟨f,_⟩ := (generic I).choose_spec.embedding (limitSystem J)
  exact ⟨f⟩

/-- The source system is given blank labels when embedded in the target.
The graph homomorphism obtained by the one-sided construction is elementary. -/
theorem elementaryEmbedding :
    Nonempty (@ElementaryEmbedding HubFormulas.lang ℕ ℕ
      (HubFormulas.model (graph J).graph) (HubFormulas.model (graph I).graph)) := by
  obtain ⟨f⟩ := systemEmbedding J I
  exact (realization J).elementary (realization I) f

/-- Lemma 3.16. The graph family is fixed independently of the other
order in each comparison. -/
theorem genericSystems :
    (letI := HubFormulas.model (graph J).graph; ℕ ⊨ graphTheory) ∧
    InfiniteSystemAt (graph J).graph (w J) ∧ unusedCount (graph J).graph = 0 ∧
    (Nonempty ((graph J).graph ≃g (graph I).graph) ↔ w J = w I) ∧
    Nonempty (@ElementaryEmbedding HubFormulas.lang ℕ ℕ
      (HubFormulas.model (graph J).graph) (HubFormulas.model (graph I).graph)) ∧
    Nonempty (@ElementaryEmbedding HubFormulas.lang ℕ ℕ
      (HubFormulas.model (graph I).graph) (HubFormulas.model (graph J).graph)) :=
  ⟨(graph J).satisfies,infiniteSystem J,noUnused J,iso_iff J I,
    elementaryEmbedding J I,elementaryEmbedding I J⟩


end VCSimpler.FO.Auxiliary.GenericGraphs
