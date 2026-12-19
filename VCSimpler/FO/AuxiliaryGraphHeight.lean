module

public import VCSimpler.FO.AuxiliarySystemIso

/-! # A countable ordinal attached to a graph

For a countable model with cofinal constants, an ordinal is assigned
exactly when every level is near. The definition only uses the
adjacency relation. It is independent of choices and invariant under
graph isomorphism.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Ordinal
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  {α β : Ordinal.{0}}

def HasHeight (M : Type) [lang.Structure M] (α : Ordinal.{0}) : Prop :=
  ∃ (l : Laws M) (cofinal : l.order.Cofinal) (p : ℕ → M) (h : MarkedPath p),
    (Survival.system (l := l) cofinal h).IsHeight α

theorem HasHeight.unique [Countable M] (a : HasHeight M α) (b : HasHeight M β) :
    α = β := by
  obtain ⟨l,c,p,h,ha⟩ := a
  obtain ⟨m,d,q,k,hb⟩ := b
  have eq := h.unique k l.order l.nodes l.marks c
  subst q
  let s := Survival.system (l := l) c h
  exact (s.height_unique ha).trans (s.height_unique hb).symm

theorem HasHeight.countable [Countable M] (a : HasHeight M α) : α < ω₁ := by
  obtain ⟨l,c,p,h,ha⟩ := a
  let s := Survival.system (l := l) c h
  exact (s.height_unique ha).symm ▸ s.height_countable

theorem HasHeight.map (e : M ≃[lang] N) (m : Laws N) (a : HasHeight M α) :
    HasHeight N α := by
  obtain ⟨l,c,p,h,ha⟩ := a
  have d := Survival.Transport.cofinal e (l := l.order) m.order c
  have k := Survival.Transport.path e h
  obtain ⟨f⟩ := Survival.Transport.system_isomorphic (L := l) (K := m) e c d h k
  exact ⟨m,d,_,k,(f.isHeight_iff _).mpr ha⟩

theorem hasHeight_iff [Countable M] (l : Laws M) :
    (∃! α, HasHeight M α) ↔ l.order.Cofinal ∧ ∀ i, NearLevel M i := by
  constructor
  · rintro ⟨_,⟨_,c,p,h,_⟩,_⟩
    exact ⟨c,fun i => ⟨_,h.near l.marks i⟩⟩
  · rintro ⟨c,near⟩
    obtain ⟨p,h,_⟩ := existsUnique_markedPath l.order l.nodes l.marks c near
    let s := Survival.system (l := l) c h
    have a : HasHeight M s.height := ⟨l,c,p,h,s.height_spec⟩
    exact ⟨s.height,a,fun _ b => b.unique a⟩

variable {V W : Type} [Countable V] [Countable W]
  {G : SimpleGraph V} {H : SimpleGraph W}

open TriangleGraph (Owner)

def GraphHeight (G : SimpleGraph V) (α : Ordinal.{0}) : Prop :=
  letI := TriangleGraph.T2.decode lang G
  HasHeight {x // Owner G x} α

theorem GraphHeight.unique (a : GraphHeight G α) (b : GraphHeight G β) : α = β := by
  let := TriangleGraph.T2.decode lang G
  exact HasHeight.unique (M := {x // Owner G x}) a b

theorem GraphHeight.countable (a : GraphHeight G α) : α < ω₁ := by
  let := TriangleGraph.T2.decode lang G
  exact HasHeight.countable (M := {x // Owner G x}) a

theorem GraphHeight.map (e : G ≃g H)
    (g : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : letI := HubFormulas.model H; W ⊨ graphTheory)
    (a : GraphHeight G α) : GraphHeight H α := by
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang H
  obtain ⟨f⟩ := (graph_iso_iff G H g h).mp ⟨e⟩
  exact HasHeight.map f ((model_iff _).mp (TriangleGraph.decode_model theory H h).1) a

theorem GraphHeight.separates
    (g : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : letI := HubFormulas.model H; W ⊨ graphTheory)
    (a : GraphHeight G α) (b : GraphHeight H β) (ne : α ≠ β) : IsEmpty (G ≃g H) :=
  ⟨fun e => ne ((a.map e g h).unique b)⟩

omit [Countable V] in
/-- Relabelling centers by their names in a presentation identifies the
decoded language with the original auxiliary structure. -/
theorem present_iso [Infinite M] {u : M → V}
    (pr : TriangleGraph.Presents G u (TriangleGraph.reports lang M)) :
    letI := TriangleGraph.T2.decode lang G
    Nonempty (M ≃[lang] {x // Owner G x}) := by
  let := TriangleGraph.T2.decode lang G
  let f : M → {x // Owner G x} := fun x => ⟨u x,pr.owns x⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => pr.inj (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨a,ha⟩ := (pr.owner _).mp x.property
    exact ⟨a,Subtype.ext ha.symm⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f bij
            map_fun' := fun {_} g => isEmptyElim g
            map_rel' := ?_ }⟩
  intro n R v
  exact (TriangleGraph.T2.read pr R true v).trans ⟨fun h => h.mpr rfl,fun h => ⟨fun _ => rfl,fun _ => h⟩⟩

/-- Every countable auxiliary model carrying a height gives a graph
with that very height. -/
theorem HasHeight.present [Countable M] (a : HasHeight M α) :
    ∃ G : SimpleGraph (TriangleGraph.Frame.Vertex M),
      (letI := HubFormulas.model G; TriangleGraph.Frame.Vertex M ⊨ graphTheory) ∧
        GraphHeight G α := by
  have sm : M ⊨ theory := (model_iff M).mpr a.choose
  let := infinite M sm
  obtain ⟨G,p,g⟩ := TriangleGraph.present_model theory M sm
  let := TriangleGraph.T2.decode lang G
  obtain ⟨e⟩ := present_iso p
  exact ⟨G,g,a.map e ((model_iff _).mp (TriangleGraph.decode_model theory G g).1)⟩

end VCSimpler.FO.Auxiliary
