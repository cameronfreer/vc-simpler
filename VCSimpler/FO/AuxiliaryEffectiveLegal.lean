module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramScheme

/-! # Bounded checks on induced diagrams for S5 -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem allSlots {l : α → List β} {P : α → β → Prop}
    (hl : Primrec l) (hp : PrimrecPred fun x : α × β => P x.1 x.2) :
    PrimrecPred fun a => ∀ x ∈ l a, P a x :=
  (PrimrecRel.forall_mem_list (PrimrecRel.swap (r := P) hp)).comp hl Primrec.id

theorem someSlot {l : α → List β} {P : α → β → Prop}
    (hl : Primrec l) (hp : PrimrecPred fun x : α × β => P x.1 x.2) :
    PrimrecPred fun a => ∃ x ∈ l a, P a x :=
  (PrimrecRel.exists_mem_list (PrimrecRel.swap (r := P) hp)).comp hl Primrec.id

theorem implies {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

theorem left {f : α → β × γ} (hf : Primrec f) : Primrec fun a => (f a).1 :=
  fst.comp hf

theorem right {f : α → β × γ} (hf : Primrec f) : Primrec fun a => (f a).2 :=
  snd.comp hf

theorem prEq {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a = g a := Primrec.eq.comp hf hg

theorem prRange {f : α → ℕ} (hf : Primrec f) : Primrec fun a => List.range (f a) :=
  list_range.comp hf

theorem prSucc {f : α → ℕ} (hf : Primrec f) : Primrec fun a => f a + 1 :=
  succ.comp hf

variable {M : Type} {m h : ℕ} {e : M ↪ Fin m} {T : EffectiveDiagram.Table} {l : List ℕ}

theorem all_span (sp : Spans e l) (p : ℕ → Prop) :
    (∀ x ∈ l, p x) ↔ ∀ x, p (number e x) := by
  refine ⟨fun h x => h _ ((sp _).mpr ⟨x,rfl⟩),fun h i hi => ?_⟩
  obtain ⟨x,rfl⟩ := (sp i).mp hi
  exact h x

theorem some_span (sp : Spans e l) (p : ℕ → Prop) :
    (∃ x ∈ l, p x) ↔ ∃ x, p (number e x) := by
  constructor
  · rintro ⟨i,hi,hp⟩
    obtain ⟨x,rfl⟩ := (sp i).mp hi
    exact ⟨x,hp⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,(sp _).mpr ⟨x,rfl⟩,hx⟩

def ord (T : EffectiveDiagram.Table) (x : ℕ) : Prop :=
  holds T (symbolCode ⟨1,SortTag.order.symbol⟩,[x]) = true

theorem pr_ord {t : α → EffectiveDiagram.Table} {x : α → ℕ}
    (ht : Primrec t) (hx : Primrec x) :
    PrimrecPred fun a => ord (t a) (x a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (const _)
    (list_cons.comp hx (const [])))) (const true)

theorem read_ord (ht : T ∈ tables h m) (x : M) :
    ord T (number e x) ↔
      @InOrder M (read (number e) h T).model x :=
  (read_rel (number e) ht (SortTag.order.symbol) ![x]).symm

def below (T : EffectiveDiagram.Table) (x y : ℕ) : Prop :=
  holds T (symbolCode ⟨2,ltSymbol⟩,[x,y]) = true

theorem pr_below {t : α → EffectiveDiagram.Table} {x y : α → ℕ}
    (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun a => below (t a) (x a) (y a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (const _)
    (list_cons.comp hx (list_cons.comp hy (const []))))) (const true)

theorem read_below (ht : T ∈ tables h m) (x y : M) :
    below T (number e x) (number e y) ↔
      @Below M (read (number e) h T).model x y :=
  (read_rel (number e) ht (ltSymbol) ![x,y]).symm

def threshold (T : EffectiveDiagram.Table) (i x : ℕ) : Prop :=
  holds T (thresholdCode i,[x]) = true

theorem pr_threshold {t : α → EffectiveDiagram.Table} {i x : α → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) :
    PrimrecPred fun a => threshold (t a) (i a) (x a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_thresholdCode.comp hi)
    (list_cons.comp hx (const [])))) (const true)

theorem read_threshold (ht : T ∈ tables h m) (i : ℕ) (x : M) :
    threshold T i (number e x) ↔
      @Threshold M (read (number e) h T).model i x :=
  (read_rel (number e) ht (thresholdSymbol i) ![x]).symm

def nodeCode (i : ℕ) : Symbol := symbolCode ⟨1,(SortTag.nodes i).symbol⟩

theorem primrec_nodeCode : Primrec nodeCode := by
  have high : Primrec (fun i : ℕ => nodeCode (i+1)) :=
    Primrec.pair (const 1) (Primrec₂.natPair.comp (succ.comp succ)
      (const (encode (Sum.inl UnsignedCode.Level.nodes : UnsignedCode.Level ⊕ SignedCode.Transition))))
  apply (nat_casesOn₁ (nodeCode 0) high).of_eq
  rintro (_|i) <;> rfl

def node (T : EffectiveDiagram.Table) (i x : ℕ) : Prop :=
  holds T (nodeCode i,[x]) = true

theorem pr_node {t : α → EffectiveDiagram.Table} {i x : α → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) :
    PrimrecPred fun a => node (t a) (i a) (x a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_nodeCode.comp hi)
    (list_cons.comp hx (const [])))) (const true)

theorem read_node (ht : T ∈ tables h m) (i : ℕ) (x : M) :
    node T i (number e x) ↔
      @Node M (read (number e) h T).model i x :=
  (read_rel (number e) ht ((SortTag.nodes i).symbol) ![x]).symm

def vertexCode (i : ℕ) : Symbol := symbolCode ⟨1,(SortTag.vertices i).symbol⟩

theorem primrec_vertexCode : Primrec vertexCode := by
  have high : Primrec (fun i : ℕ => vertexCode (i+1)) :=
    Primrec.pair (const 1) (Primrec₂.natPair.comp (succ.comp succ)
      (const (encode (Sum.inl UnsignedCode.Level.vertices : UnsignedCode.Level ⊕ SignedCode.Transition))))
  apply (nat_casesOn₁ (vertexCode 0) high).of_eq
  rintro (_|i) <;> rfl

def vertex (T : EffectiveDiagram.Table) (i x : ℕ) : Prop :=
  holds T (vertexCode i,[x]) = true

theorem pr_vertex {t : α → EffectiveDiagram.Table} {i x : α → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) :
    PrimrecPred fun a => vertex (t a) (i a) (x a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_vertexCode.comp hi)
    (list_cons.comp hx (const [])))) (const true)

theorem read_vertex (ht : T ∈ tables h m) (i : ℕ) (x : M) :
    vertex T i (number e x) ↔
      @Vertex M (read (number e) h T).model i x :=
  (read_rel (number e) ht ((SortTag.vertices i).symbol) ![x]).symm

def parentCode (i : ℕ) : Symbol := symbolCode ⟨2,parentSymbol i⟩

theorem primrec_parentCode : Primrec parentCode := by
  exact Primrec.pair (const 2) (Primrec₂.natPair.comp (succ.comp succ)
    (const (encode (Sum.inr SignedCode.Transition.parent : UnsignedCode.Level ⊕ SignedCode.Transition))))

def parent (T : EffectiveDiagram.Table) (i x y : ℕ) : Prop :=
  holds T (parentCode i,[x,y]) = true

theorem pr_parent {t : α → EffectiveDiagram.Table} {i x y : α → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun a => parent (t a) (i a) (x a) (y a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_parentCode.comp hi)
    (list_cons.comp hx (list_cons.comp hy (const []))))) (const true)

theorem read_parent (ht : T ∈ tables h m) (i : ℕ) (x y : M) :
    parent T i (number e x) (number e y) ↔
      @Parent M (read (number e) h T).model i x y :=
  (read_rel (number e) ht (parentSymbol i) ![x,y]).symm

def simCode (i : ℕ) : Symbol := symbolCode ⟨3,similaritySymbol i⟩

theorem primrec_simCode : Primrec simCode := by
  have high : Primrec (fun i : ℕ => simCode (i+1)) :=
    Primrec.pair (const 3) (Primrec₂.natPair.comp (succ.comp succ)
      (const (encode (Sum.inl UnsignedCode.Level.similarity : UnsignedCode.Level ⊕ SignedCode.Transition))))
  apply (nat_casesOn₁ (simCode 0) high).of_eq
  rintro (_|i) <;> rfl

def sim (T : EffectiveDiagram.Table) (i x y z : ℕ) : Prop :=
  holds T (simCode i,[x,y,z]) = true

theorem pr_sim {t : α → EffectiveDiagram.Table} {i x y z : α → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    PrimrecPred fun a => sim (t a) (i a) (x a) (y a) (z a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_simCode.comp hi)
    (list_cons.comp hx (list_cons.comp hy (list_cons.comp hz (const [])))))) (const true)

theorem read_sim (ht : T ∈ tables h m) (i : ℕ) (x y z : M) :
    sim T i (number e x) (number e y) (number e z) ↔
      @Similarity M (read (number e) h T).model i x y z :=
  (read_rel (number e) ht (similaritySymbol i) ![x,y,z]).symm

def weightCode (i : ℕ) : Symbol := symbolCode ⟨3,weightSymbol i⟩

theorem primrec_weightCode : Primrec weightCode := by
  have high : Primrec (fun i : ℕ => weightCode (i+1)) :=
    Primrec.pair (const 3) (Primrec₂.natPair.comp (succ.comp succ)
      (const (encode (Sum.inl UnsignedCode.Level.weight : UnsignedCode.Level ⊕ SignedCode.Transition))))
  apply (nat_casesOn₁ (weightCode 0) high).of_eq
  rintro (_|i) <;> rfl

def weight (T : EffectiveDiagram.Table) (i x y z : ℕ) : Prop :=
  holds T (weightCode i,[x,y,z]) = true

theorem pr_weight {t : α → EffectiveDiagram.Table} {i x y z : α → ℕ}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    PrimrecPred fun a => weight (t a) (i a) (x a) (y a) (z a) :=
  Primrec.eq.comp (primrec_holds.comp ht (Primrec.pair (primrec_weightCode.comp hi)
    (list_cons.comp hx (list_cons.comp hy (list_cons.comp hz (const [])))))) (const true)

theorem read_weight (ht : T ∈ tables h m) (i : ℕ) (x y z : M) :
    weight T i (number e x) (number e y) (number e z) ↔
      @Weight M (read (number e) h T).model i x y z :=
  (read_rel (number e) ht (weightSymbol i) ![x,y,z]).symm

theorem prNe {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ≠ g a := (prEq hf hg).not

/-- Unique existence within the selected slots. -/
def uniqueSlot (d : List ℕ) (p : ℕ → Prop) :=
  ∃ x ∈ d, p x ∧ ∀ y ∈ d, p y → y = x

theorem prUnique {l : α → List ℕ} {P : α → ℕ → Prop}
    (hl : Primrec l) (hp : PrimrecPred fun x : α × ℕ => P x.1 x.2) :
    PrimrecPred fun a => uniqueSlot (l a) (P a) := by
  unfold uniqueSlot
  apply someSlot hl
  apply PrimrecPred.and hp
  apply allSlots (hl.comp fst)
  exact implies (hp.comp ((fst.comp fst).pair snd)) (prEq snd (snd.comp fst))

theorem unique_span (sp : Spans e l) (p : ℕ → Prop) :
    uniqueSlot l p ↔ ∃! x, p (number e x) := by
  simp only [uniqueSlot,some_span sp,all_span sp,(number e).injective.eq_iff,ExistsUnique]

theorem prId : Primrec (fun x : α => x) := Primrec.id


end VCSimpler.FO.Auxiliary.EffectiveLegal
