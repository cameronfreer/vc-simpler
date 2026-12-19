module

public import VCSimpler.FO.AuxiliaryListedEdges
public import VCSimpler.FO.AuxiliaryMaps
public import VCSimpler.FO.AuxiliaryPaths
public import VCSimpler.FO.AuxiliaryHenson
public import VCSimpler.FO.AuxiliaryExtension
public import VCSimpler.FO.AuxiliaryUniversal
public import VCSimpler.FO.UnsignedAdmissionFinite

/-! # Assembling the local axioms in the finite-level language

This fragment includes S1–S3 and the graph and output conditions of S4.
The remaining block and weight constraints on maps, and the selection
of legal S5 requests, are separate obligations.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

def admitted : Menu := fun _ p => UnsignedCode.Admissible p

noncomputable def localTheory : lang.Theory :=
  orderTheory ∪ nodeTheory ∪ markTheory ∪ weightTheory ∪ rowTypingTheory ∪
    tableTheory admitted ∪ mapTheory

variable {M : Type} [lang.Structure M]

theorem localTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ localTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · exact orderTheory_forall_exists h
  · exact nodeTheory_forall_exists h
  · exact markTheory_forall_exists h
  · exact weightTheory_forall_exists h
  · exact rowTypingTheory_forall_exists h
  · exact tableTheory_forall_exists h
  · exact mapTheory_forall_exists h

structure LocalLaws (M : Type) [lang.Structure M] : Prop where
  order : OrderLaws M
  nodes : NodeLaws M
  marks : MarkLaws M
  weights : WeightLaws M
  typing : RowTyping M
  tables : TableLaws admitted M
  maps : ∀ (n : ℕ) [NeZero n], MapLaws n M

theorem model_local_iff (M : Type) [lang.Structure M] :
    M ⊨ localTheory ↔ LocalLaws M := by
  simp only [localTheory, Theory.model_union_iff, model_order_iff, model_node_iff,
    model_mark_iff, model_weight_iff, model_rowTyping_iff, model_table_iff, model_map_iff]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun ⟨a,b,c,d,e,f,g⟩ => ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩⟩

theorem order_subset_local : orderTheory ⊆ localTheory :=
  fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))

/-- No distinctness or diagonal clause occurs in the typing axiom. -/
theorem LocalLaws.listed_edges (laws : LocalLaws M) {n : ℕ} [NeZero n]
    {a : Fin n → Fin (width n) → M} {u v : M} (pos : Row n a u v) (r : Fin n) :
    Function.Injective (a r) ∧
    Row n (fun _ => a r) (laws.order.value 1) (laws.order.value 1) :=
  (laws.typing n a u v pos).edges laws.order laws.tables pos r

theorem LocalLaws.path_iff (laws : LocalLaws M) (cofinal : laws.order.Cofinal) :
    (∃! p : ℕ → M, MarkedPath p) ↔ ∀ i, NearLevel M i := by
  refine ⟨?_, existsUnique_markedPath laws.order laws.nodes laws.marks cofinal⟩
  rintro ⟨p, path, _⟩ i
  exact ⟨p i, path.near laws.marks i⟩

/-- Applies unchanged after further auxiliary axioms have been imposed. -/
theorem centered_partition {V : Type} {S : lang.Theory} (extendsLocal : localTheory ⊆ S)
    (G : SimpleGraph V) :
    letI := HubFormulas.model G
    V ⊨ TriangleGraph.theory S → HensonPartition G :=
  henson_partition (order_subset_local.trans extendsLocal) G

end VCSimpler.FO.Auxiliary
