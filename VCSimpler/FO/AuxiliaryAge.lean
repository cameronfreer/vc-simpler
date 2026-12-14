module

public import VCSimpler.FO.AuxiliaryAgeWitness

/-! # Proposition 3.6. Failure of cofinal amalgamation in the graph age -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

open GraphAge GraphAge.Diagram Obstruction

/-- Every model of the complete graph theory has the same finite diagrams. -/
theorem occurs [Nonempty V] (m : Models G) {α : Type} [Finite α] (d : Age graphTheory α) :
    letI := HubFormulas.model G
    ∃ x : α → V, d.val.Occurs x := by
  let := HubFormulas.model G
  have : V ⊨ graphTheory := m
  let σ : HubFormulas.lang.Sentence :=
    Formula.iExs α (Formula.relabel Sum.inr d.val.formula)
  have iff (X : Type) [HubFormulas.lang.Structure X] :
      X ⊨ σ ↔ ∃ x : α → X, d.val.Occurs x := by
    simp [σ,Sentence.Realize,Formula.realize_iExs,Formula.realize_relabel,realize_formula]
  obtain ⟨p,hp⟩ := d.property
  obtain ⟨X,x,rfl⟩ := graphTheory.exists_modelType_is_realized_in p
  exact (iff V).mp ((graphTheory_isComplete.realize_sentence_iff σ X).mp
    ((iff X).mpr ⟨x,(mem_types graphTheory _ x).mp hp⟩) |>.realize_sentence V)

theorem nat_model : Nonempty (NatModel graphTheory) := by
  obtain ⟨M⟩ := graph_satisfiable
  obtain ⟨G,_⟩ := Smallness.graph_realization (graphTheory.typeOf (fun _ : Unit => Classical.arbitrary M))
  exact ⟨G⟩

private theorem highest {X : Type} [lang.Structure X] (l : Auxiliary.Laws X)
    (o : Fin n → X) (h : ∃ j, Marked 0 (o j)) :
    ∃ k i, Marked k (o i) ∧ ∀ z ∈ Set.range o, ∀ j > k, ¬ Marked j z := by
  let S (i : Fin n) := {k | Marked k (o i)}
  have fin (i) : (S i).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra ne
    exact l.order.disjoint (.nodes a) (.nodes b) (by simpa using ne) _
      (l.marks.typed _ _ ha) (l.marks.typed _ _ hb)
  have all := Set.finite_iUnion fin
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk,maximal⟩ := all.exists_maximal ⟨0,Set.mem_iUnion.mpr ⟨i,hi⟩⟩
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hk
  refine ⟨k,a,ha,?_⟩
  rintro _ ⟨b,rfl⟩ j gt hj
  exact gt.not_ge (maximal (Set.mem_iUnion.mpr ⟨b,hj⟩) gt.le)

private theorem seed [Nonempty V] (m : Models G) :
    ∃ d : Age graphTheory (Fin 1), Forces d.val 0 (through 0) := by
  let := HubFormulas.model G
  let := T2.decode lang G
  have l := (Auxiliary.model_iff _).mp (TriangleGraph.decode_model theory G m).1
  obtain ⟨u,hu⟩ := l.marks.nonempty 1
  obtain ⟨x,hx⟩ := (l.nodes.parent 0 u (l.marks.typed _ _ hu)).exists
  let a : Fin 1 ↪ V := ⟨fun _ => x.val,fun _ _ _ => Subsingleton.elim ..⟩
  obtain ⟨d,_,h⟩ := force m a 0 (through_existential 0)
    ⟨x,.inl rfl,(realize_through 0 x).mpr ⟨u,hu,hx⟩⟩
  exact ⟨d,h⟩

private theorem paint_force [Countable V] [lang.Structure (Center G)]
    (L : Auxiliary.Laws (Center G)) (A : Presents G Subtype.val (reports lang (Center G)))
    (a : Fin n ↪ V) (o : Fin n → Center G) (ho : ∀ i, Anchored G (a i) (o i))
    (i : Fin n) {k : ℕ} {C : ℕ → Center G → Prop}
    (v : Remarking.Valid L.order C) (keep : Remarking.Preserves k (Set.range o) C)
    {φ : lang.BoundedFormula Empty 1} (ex : φ.IsExistential)
    (r : letI := Construction.Paint.model C; φ.Realize default ![o i]) :
    ∃ c : Age graphTheory (Fin n), Over c.val (G.comap a) ∧ Forces c.val i φ := by
  have agr := reports_agree keep
  have law := painted L v
  let := Construction.Paint.model C
  have m := (Auxiliary.model_iff _).mpr law
  have := Auxiliary.infinite _ m
  obtain ⟨H,B,mh⟩ := present_model theory (Center G) m
  obtain ⟨b,hb,anchor⟩ := recopy A B a o ho agr
  have : Nonempty (Frame.Vertex (Center G)) := ⟨b i⟩
  obtain ⟨c,hc,f⟩ := force (G := H) mh b i ex (label_present B (anchor i) r)
  exact ⟨c,fun x y => (hc x y).trans (hb x y),f⟩

theorem incompatible_forces {c e : GraphAge.Diagram (Fin n)} (i : Fin n) (k : ℕ)
    (h : Forces c i (through k)) (g : Forces e i (beside k)) :
    ¬ GraphAge.Diagram.Compatible graphTheory c e := by
  rintro ⟨M,x,hc,he⟩
  obtain ⟨G,eq,_⟩ := TriangleGraph.models_are_graphs theory M M.is_model
  have m : Models G := by unfold Models; rw [eq]; exact M.is_model
  have conv (d : GraphAge.Diagram (Fin n)) (occ : d.Occurs x) :
      letI := HubFormulas.model G
      d.Occurs x := by rw [eq]; exact occ
  let := T2.decode lang G
  have l := (Auxiliary.model_iff _).mp (TriangleGraph.decode_model theory G m).1
  obtain ⟨z,hz,h1⟩ := h G m x (conv _ hc)
  obtain ⟨w,hw,h2⟩ := g G m x (conv _ he)
  obtain rfl := anchor_unique ((TriangleGraph.model_iff theory G).mp m).1 hz hw
  exact Obstruction.incompatible l.order l.nodes l.marks k z ⟨h1,h2⟩

/-- Starting from a single named vertex and its finite witnesses, every
enlargement admits two incompatible extensions naming the entire enlargement. -/
theorem no_cofinal_amalgamation :
    ∃ d : Age graphTheory (Fin 1), ∀ b : Age graphTheory (Fin 1), d ≤ b →
      ∃ c e : Age graphTheory (Fin b.val.n),
        Over c.val b.val.graph ∧ Over e.val b.val.graph ∧
        ¬ GraphAge.Diagram.Compatible graphTheory c.val e.val := by
  obtain ⟨M⟩ := nat_model
  let G := M.graph
  have m : Models G := M.satisfies
  let := HubFormulas.model G
  let := T2.decode lang G
  obtain ⟨d,hd⟩ := seed m
  refine ⟨d,?_⟩
  intro b db
  obtain ⟨x,hx⟩ := occurs m b
  obtain ⟨z,hz,h⟩ := hd G m x (hx.restrict db)
  obtain ⟨a,ha,edges⟩ := hx
  obtain ⟨mS,A⟩ := TriangleGraph.decode_model theory G m
  have L := (Auxiliary.model_iff _).mp mS
  choose o ho using fun i => anchor_exists A.laws (a i)
  rw [← ha 0] at hz
  obtain rfl := anchor_unique A.laws (ho _) hz
  obtain ⟨u,hu,par⟩ := (realize_through 0 _).mp h
  obtain ⟨k,i,hi,clear⟩ := highest L o ⟨_,L.marks.parent _ _ _ hu par⟩
  obtain ⟨C,D,s⟩ := split L hi (Set.finite_range o) clear
  obtain ⟨w,hw,pw⟩ := s.through
  have left : letI := Construction.Paint.model C; (through k).Realize default ![o i] := by
    have mc := (Construction.Paint.marked C _ _).mpr hw
    let := Construction.Paint.model C
    exact (realize_through _ _).mpr ⟨w,mc,pw⟩
  obtain ⟨y,⟨v,hv,pv⟩,sim⟩ := s.beside
  have right : letI := Construction.Paint.model D; (beside k).Realize default ![o i] := by
    have t := (Construction.Paint.threshold D _ _).mpr (L.order.threshold_value (k+1))
    have md := (Construction.Paint.marked D _ _).mpr hv
    let := Construction.Paint.model D
    exact (realize_beside _ _).mpr ⟨y,v,_,md,pv,t,sim⟩
  obtain ⟨c,hc,fc⟩ := paint_force L A a o ho i s.left s.keepLeft (through_existential k) left
  obtain ⟨e,he,fe⟩ := paint_force L A a o ho i s.right s.keepRight (beside_existential k) right
  exact ⟨c,e,fun x y => (hc x y).trans (edges x y),fun x y => (he x y).trans (edges x y),
    incompatible_forces i k fc fe⟩

end VCSimpler.FO.Auxiliary.AgeProof
