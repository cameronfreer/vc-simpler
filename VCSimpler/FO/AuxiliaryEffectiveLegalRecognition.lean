module

public import VCSimpler.FO.AuxiliaryEffectiveLegalRequest

/-! # Reducing S5 recognition to the row, table and map conditions -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

open ExtensionRequest

variable {I U X : Type} {h n : ℕ} {o r : List ℕ} {T : EffectiveDiagram.Table}
  {e : U ⊕ X ≃ Fin n} {extra : BlockCondition}

/-- S3 and S4, after checking the unmarked S1 and S2. -/
def Remaining (h : ℕ) (M : Type) [lang.Structure M] (extra : BlockCondition) : Prop :=
  RowTyping M ∧ TableLaws admitted M ∧
  (∀ (n : ℕ) [NeZero n], n < h → MapLaws n M) ∧
  (∀ (n : ℕ) [NeZero n], n < h → MapWeightLaws n M) ∧
  (∀ (n : ℕ) [NeZero n], n < h → extra n M)

/-- The remaining check may use the S1 and S2 laws. It only needs to
work for lists of distinct positions in a valid unmarked table. -/
def ChecksRest (extra : BlockCondition) (test : Sample → Prop) : Prop :=
  ∀ {M : Type} [Finite M] {m h : ℕ} {f : M ↪ Fin m} {d : List ℕ}
    {T : EffectiveDiagram.Table}, d.Nodup → Spans f d → T ∈ tables h m →
    letI := (read (number f) h T).model
    FiniteOrderLaws h M → NodeLaws M → WeightLaws M →
    (test (h,d,T) ↔ Remaining h M extra)

def basic (p : Sample) : Prop :=
  (separated p.1 p.2.1 p.2.2 ∧ ordered p.1 p.2.1 p.2.2) ∧
  tree p.1 p.2.1 p.2.2 ∧ weights p.1 p.2.1 p.2.2

theorem primrec_basic : PrimrecPred basic :=
  (primrec_separated.and primrec_ordered).and (primrec_tree.and primrec_weights)

variable {test : Sample → Prop}

def check (test : Sample → Prop) (p : Sample) := basic p ∧ test p

theorem check_iff (ok : ChecksRest extra test) {M : Type} [Finite M]
    {f : M ↪ Fin n} {d : List ℕ} (nd : d.Nodup) (sp : Spans f d) (ht : T ∈ tables h n) :
    check test (h,d,T) ↔ @FiniteLaws h M (read (number f) h T).model extra := by
  let _ := (read (number f) h T).model
  simp only [check,basic,order_iff sp ht,tree_iff sp ht,weights_iff sp ht]
  constructor
  · rintro ⟨⟨a,b,c⟩,v⟩
    obtain ⟨d,e,f,g,i⟩ := (ok nd sp ht a b c).mp v
    exact ⟨a,b,c,d,e,f,g,i⟩
  · intro v
    exact ⟨⟨v.order,v.nodes,v.weights⟩,(ok nd sp ht v.order v.nodes v.weights).mpr
      ⟨v.typing,v.tables,v.maps,v.mapWeights,v.blocks⟩⟩

def fullSample (p : Input) : Sample := (p.1,List.range (p.2.1+1),p.2.2.2.2)

def rootSample (p : Input) : Sample := (p.1,p.2.2.2)

theorem primrec_fullSample : Primrec fullSample :=
  fst.pair ((list_range.comp (succ.comp (fst.comp snd))).pair (snd.comp (snd.comp (snd.comp snd))))

theorem primrec_rootSample : Primrec rootSample := fst.pair (snd.comp (snd.comp snd))

def accept (test : Sample → Prop) (p : Input) :=
  (p ∈ candidates p.1 p.2.1 ∧ shape p) ∧
  check test (fullSample p) ∧ check test (rootSample p)

theorem primrec_accept (pt : PrimrecPred test) : PrimrecPred (accept test) :=
  (primrec_candidate.and primrec_shape).and
    (((primrec_basic.and pt).comp primrec_fullSample).and
      ((primrec_basic.and pt).comp primrec_rootSample))

private theorem candidates_spec (hp : (h,n,o,r,T) ∈ candidates h n) :
    o.Sublist (List.range n) ∧ r.Sublist (List.range n) ∧ T ∈ tables h (n+1) := by
  obtain ⟨o',ho,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨r',hr,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨List.mem_sublists'.mp ho,List.mem_sublists'.mp hr,ht⟩

theorem accept_iff (ok : ChecksRest extra test) (p : Input) :
    accept test p ↔ p ∈ legalInputs extra := by
  rcases p with ⟨h,n,o,r,T⟩
  constructor
  · rintro ⟨⟨hp,s⟩,a,b⟩
    obtain ⟨ho,hr,ht⟩ := candidates_spec hp
    obtain ⟨I,U,X,fi,fu,fx,old,e,so,sr⟩ := layout
      (fun i hi => List.mem_range.mp (ho.subset hi))
      (fun i hi => List.mem_range.mp (hr.subset hi)) s.2.1
    have full := (check_iff ok List.nodup_range (positions_span e) ht).mp a
    have root := (check_iff ok (List.nodup_range.sublist hr) sr ht).mp b
    exact ⟨hp,I,U,X,fi,fu,fx,reconstruct old so sr s ht full root⟩
  · rintro ⟨hp,I,U,X,fi,fu,fx,q,hq,e,eq,a⟩
    change q.height = h at eq
    subst h
    obtain ⟨_,hr,_⟩ := candidates_spec hp
    change Represents q e o r T at a
    refine ⟨⟨hp,shape_of_legal a hq⟩,?_,?_⟩
    · apply (check_iff ok List.nodup_range (positions_span e) a.valid).mpr
      rw [a.full]
      exact hq.full
    · apply (check_iff ok (List.nodup_range.sublist hr) a.root a.valid).mpr
      have eq : read (number (q.rootInclusion.trans (positions e))) q.height T = q.root := by
        change (read (number (positions e)) q.height T).restrict q.rootInclusion = q.root
        rw [a.full]
        rfl
      rw [eq]
      exact hq.root

theorem primrec_legalInputs (ok : ChecksRest extra test) (pt : PrimrecPred test) :
    PrimrecPred (· ∈ legalInputs extra) :=
  (primrec_accept pt).of_eq (accept_iff ok)

private theorem toRE {α : Type} [Primcodable α] {p : α → Prop} (hp : PrimrecPred p) :
    REPred p := by
  obtain ⟨d,hd⟩ := hp
  exact ComputablePred.to_re ⟨d,hd.to_comp⟩

theorem re_legalInputs (ok : ChecksRest extra test) (pt : REPred test) :
    REPred (· ∈ legalInputs extra) := by
  have c : REPred (check test) := (toRE primrec_basic).and pt
  have cf : REPred (fun p => check test (fullSample p)) := c.comp primrec_fullSample.to_comp
  have cr : REPred (fun p => check test (rootSample p)) := c.comp primrec_rootSample.to_comp
  have a : REPred (accept test) := (toRE (primrec_candidate.and primrec_shape)).and (cf.and cr)
  exact a.of_eq (accept_iff ok)

end VCSimpler.FO.Auxiliary.EffectiveLegal
