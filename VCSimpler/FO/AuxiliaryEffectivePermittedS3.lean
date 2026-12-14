module

public import VCSimpler.FO.AuxiliaryEffectivePermittedUniversal

/-! # An effective universal presentation of S3

Every violation is already witnessed on a finite induced structure.
For row typing we include the two outputs and a possible witness to
failure of the zero-weight requirement. For a light-set test we include
the vertices and every named threshold through the level.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec TauCeti
open EffectiveSearch EffectiveLegal

namespace Exclusion

variable {M : Type} [lang.Structure M]

omit [lang.Structure M] in
/-- Factor a finite tuple through its range, retaining arbitrary equalities. -/
theorem factor {I : Type} [Finite I] (u : I → M) :
    ∃ k, ∃ v : Fin k ↪ M, ∃ w : I → Fin k, ∀ i, v (w i) = u i := by
  let _ := Fintype.ofFinite (Set.range u)
  let e := Fintype.equivFin (Set.range u)
  refine ⟨_,e.symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => e ⟨u i,Set.mem_range_self i⟩,?_⟩
  intro i
  exact congrArg Subtype.val (e.symm_apply_apply _)

/-- Testing all finite restrictions recovers even the guard comparing
two unequal vertex values in a row. -/
theorem typing_of_restrictions
    (ok : ∀ h k (v : Fin k ↪ M), @RowTyping _ (Restriction.diagram h v).model) :
    RowTyping M := by
  intro n nz a u v row
  have test (t : M) :
      (∀ i j, Vertex (n-1) (a i j)) ∧
      (Threshold 0 t → ∀ i j r s, a i j ≠ a r s → Weight (n-1) (a i j) (a r s) t) ∧
      (∃ j, 1 ≤ j ∧ j ≤ n ∧ Threshold j u) ∧
      (∃ j, 1 ≤ j ∧ j ≤ n ∧ Threshold j v) := by
    obtain ⟨k,f,w,eq⟩ := factor (Sum.elim (Function.uncurry a) ![u,v,t])
    let b := fun i j => w (.inl (i,j))
    let z := fun i => w (.inr i)
    have hb (i j) : f (b i j) = a i j := eq (.inl (i,j))
    have hu : f (z 0) = u := eq (.inr 0)
    have hv : f (z 1) = v := eq (.inr 1)
    have ht : f (z 2) = t := eq (.inr 2)
    let _ := (Restriction.diagram n f).model
    have input : Row n b (z 0) (z 1) := by
      rw [Restriction.row_iff,hu,hv,show (fun i => f ∘ b i) = a from funext fun i => funext (hb i)]
      exact ⟨le_rfl,row⟩
    obtain ⟨vert,light,⟨i,lo,hi,gi⟩,⟨j,lj,hj,ej⟩⟩ := ok n k f _ _ _ _ input
    refine ⟨fun r s => ?_,?_,⟨i,lo,hi,?_⟩,⟨j,lj,hj,?_⟩⟩
    · rw [← hb]
      exact ((Restriction.vertex_iff n f _ _).mp (vert r s)).2
    · intro zero r s r' s' ne
      have zero' : Threshold 0 (z 2) :=
        (Restriction.threshold_iff n f _ _).mpr ⟨Nat.zero_le _,ht.symm ▸ zero⟩
      have diff : b r s ≠ b r' s' :=
        fun e => ne ((hb r s).symm.trans ((congrArg f e).trans (hb r' s')))
      rw [← hb r s,← hb r' s',← ht]
      exact ((Restriction.weight_iff n f _ _ _ _).mp (light _ zero' r s r' s' diff)).2
    · rw [← hu]
      exact ((Restriction.threshold_iff n f _ _).mp gi).2
    · rw [← hv]
      exact ((Restriction.threshold_iff n f _ _).mp ej).2
  exact ⟨(test u).1, fun t => (test t).2.1, (test u).2.2.1, (test u).2.2.2⟩

theorem tables_of_restrictions {menu : Menu}
    (ok : ∀ h k (v : Fin k ↪ M), @TableLaws menu _ (Restriction.diagram h v).model) :
    TableLaws menu M := by
  intro n m nz bound x t names light
  obtain ⟨k,f,w,eq⟩ := factor (Sum.elim x t)
  let y := w ∘ Sum.inl
  let s := w ∘ Sum.inr
  have hx : f ∘ y = x := funext fun i => eq (.inl i)
  have ht : f ∘ s = t := funext fun i => eq (.inr i)
  have level : n-1 < n := by have := nz.out; omega
  let _ := (Restriction.diagram n f).model
  have named : ∀ i, Threshold i.val (s i) := by
    intro i
    apply (Restriction.threshold_iff n f _ _).mpr
    exact ⟨Nat.le_of_lt_succ i.isLt, (show f (s i) = t i from congrFun ht i).symm ▸ names i⟩
  have lit : Light (n-1) y (s 0) := by
    constructor
    · intro i
      apply (Restriction.vertex_iff n f _ _).mpr
      exact ⟨level, (show f (y i) = x i from congrFun hx i).symm ▸ light.1 i⟩
    · intro i j ne
      apply (Restriction.weight_iff n f _ _ _ _).mpr
      exact ⟨level, by
        change Weight (n-1) ((f ∘ y) i) ((f ∘ y) j) ((f ∘ s) 0)
        rw [hx,ht]
        exact light.2 i j ne⟩
  have p := ok n k f n m bound y s named lit
  rw [Restriction.readTable_eq le_rfl f,hx,ht] at p
  exact p

end Exclusion

/-- The S3 axioms with conjunctions in a fixed effective order. -/
def s3Theory : lang.Theory := Exclusion.theory checkS3

theorem re_S3 : REPred (axiomCodes s3Theory) :=
  Exclusion.re_theory primrec_checkS3

theorem s3Theory_universal {σ : lang.Sentence} (h : σ ∈ s3Theory) :
    ∃ k, ∃ φ : Form k, φ.IsQF ∧ σ = φ.alls :=
  Exclusion.universal h

theorem s3Theory_forall_exists {σ : lang.Sentence} (h : σ ∈ s3Theory) :
    ∃ k, ∃ φ : Form k, φ.IsExistential ∧ σ = φ.alls :=
  Exclusion.forall_exists h

theorem model_s3Theory_iff (M : Type) [lang.Structure M] :
    M ⊨ s3Theory ↔ RowTyping M ∧ TableLaws admitted M := by
  let P : Exclusion.Property := fun _ n S => @RowTyping (Fin n) S ∧ @TableLaws admitted (Fin n) S
  have ok : Exclusion.Checks checkS3 P := fun {_ n _} ht =>
    checkS3_iff (Exclusion.spans_range n) ht
  rw [s3Theory,Exclusion.model_iff ok]
  constructor
  · intro all
    exact ⟨Exclusion.typing_of_restrictions (fun h n v => (all h n v v.injective).1),
      Exclusion.tables_of_restrictions (fun h n v => (all h n v v.injective).2)⟩
  · rintro ⟨ty,tab⟩ h n v hv
    exact ⟨Restriction.typing h ty hv, Restriction.tables h v tab⟩

theorem model_s3Theory_iff_original (M : Type) [lang.Structure M] :
    M ⊨ s3Theory ↔ M ⊨ rowTypingTheory ∪ tableTheory admitted := by
  rw [model_s3Theory_iff, Theory.model_union_iff,model_rowTyping_iff,model_table_iff]

end VCSimpler.FO.Auxiliary.EffectiveDiagram
