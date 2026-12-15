module

public import VCSimpler.FO.AuxiliaryCenterPrefix
public import VCSimpler.FO.AuxiliaryComputableRecovery
public import VCSimpler.FO.AuxiliaryEffectiveDecision

/-! # Elementary diagrams of computable auxiliary models

For a formula with n parameters, present the model as a graph with the
first n centers in the first n positions. Translate the formula and use
the graph decision procedure. The input atomic diagram suffices.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph
open TriangleGraph.Frame.Effective (Correct presents_comap)
open EffectiveDiagram (Atom)
open EffectiveDecision (translateCode prim_translateCode translateCode_correct)
open Recovery (front front_centers family computable_family realize_translation)
open scoped EffectiveDiagram

/-- One procedure answers all formulas with the first n named elements of
any member of the input family. A formula can repeat or omit any of the names. -/
theorem elementaryDiagram_family {ι : Type} [Primcodable ι]
    {M : ι → lang.Structure ℕ} {A : ι → Atom → Prop}
    (m : ∀ i, letI := M i; ℕ ⊨ theory)
    (corr : ∀ i, letI := M i; Correct (A i))
    (ha : ComputablePred fun p : ι × Atom => A p.1 p.2) :
    ∃ d : ι × ℕ × ℕ → Bool, Computable d ∧
      ∀ i n (φ : EffectiveDiagram.Form n),
        letI := M i
        d (i,n,φ.code) = true ↔ φ.Realize default Fin.val := by
  have presents (p : ι × ℕ) : letI := M p.1
      Presents (family A p) ((front p.2).symm ∘ centerNumber) (reports lang ℕ) :=
    letI := M p.1
    presents_comap _ (graphOfDiagram_presents (corr p.1))
  obtain ⟨d,hd,ok⟩ := PrimeEffective.computable_bounded_family (G := family A)
    (fun p => by
      let := M p.1
      exact ((presents p).model_iff theory).mpr (m p.1))
    (computable_family ha)
  let f (p : ι × ℕ × ℕ) := ((p.1,p.2.1),p.2.1,translateCode p.2.1 p.2.2)
  have hf : Computable f := by
    have h : Primrec f := (Primrec.fst.pair (Primrec.fst.comp .snd)).pair
      ((Primrec.fst.comp .snd).pair
        (prim_translateCode.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))
    exact h.to_comp
  refine ⟨d ∘ f,hd.comp hf,?_⟩
  intro i n φ
  let := M i
  obtain ⟨ψ,e,good⟩ := realize_translation (presents (i,n)) φ (translateCode_correct φ)
  have ids : ((front n).symm ∘ centerNumber) ∘ (Fin.val : Fin n → ℕ) = Fin.val :=
    funext (front_centers n)
  change d ((i,n),n,translateCode n φ.code) = true ↔ _
  rw [← e, ok]
  dsimp only at good
  rw [ids] at good
  exact good

/-- The set of true formula codes, with ill-formed codes and wrong arities excluded. -/
theorem computable_diagramCodes {ι : Type} [Primcodable ι]
    {M : ι → lang.Structure ℕ} {A : ι → Atom → Prop}
    (m : ∀ i, letI := M i; ℕ ⊨ theory)
    (corr : ∀ i, letI := M i; Correct (A i))
    (ha : ComputablePred fun p : ι × Atom => A p.1 p.2) :
    ComputablePred fun p : ι × ℕ × ℕ => letI := M p.1
      ∃ φ : EffectiveDiagram.Form p.2.1, φ.code = p.2.2 ∧ φ.Realize default Fin.val := by
  obtain ⟨d,hd,ok⟩ := elementaryDiagram_family (M := M) (A := A) m corr ha
  have valid := (EffectiveDecision.prim_form.comp (Primrec.snd (α := ι))).computablePred
  have yes : ComputablePred (fun p => d p = true) := ComputablePred.computable_iff.mpr ⟨_,hd,rfl⟩
  apply (valid.and yes).of_eq
  rintro ⟨i,n,x⟩
  dsimp only
  constructor
  · rintro ⟨⟨φ,rfl⟩,h⟩
    exact ⟨φ,rfl,(ok i n φ).mp h⟩
  · rintro ⟨φ,rfl,h⟩
    exact ⟨⟨φ,rfl⟩,(ok i n φ).mpr h⟩

/-- Decidability with parameters in the auxiliary language. -/
def ElementaryDiagram (M : lang.Structure ℕ) :=
  letI := M
  ∃ d : ℕ × ℕ → Bool, Computable d ∧
    ∀ n (φ : EffectiveDiagram.Form n), d (n,φ.code) = true ↔ φ.Realize default Fin.val

theorem elementaryDiagram {M : lang.Structure ℕ} {A : Atom → Prop}
    (m : letI := M; ℕ ⊨ theory) (corr : letI := M; Correct A)
    (ha : ComputablePred A) : ElementaryDiagram M := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨d,hd,ok⟩ := elementaryDiagram_family (ι := Unit) (M := fun _ => M)
    (A := fun _ => A) (fun _ => m) (fun _ => corr) ⟨fun p => a p.2, ha.comp .snd⟩
  exact ⟨fun z => d ((),z),hd.comp ((Computable.const ()).pair .id),ok ()⟩

/-- The elementary diagrams are computable on the same family of configurations
used for the continuous reduction. -/
theorem ComputableFamily.elementary {ι : Type} [Primcodable ι] {M : ι → SModel}
    (h : ComputableFamily M) :
    ∃ d : ι × ℕ × ℕ → Bool, Computable d ∧
      ∀ i n (φ : EffectiveDiagram.Form n),
        letI := (M i).val.toStructure
        d (i,n,φ.code) = true ↔ φ.Realize default Fin.val :=
  elementaryDiagram_family (M := fun i => (M i).val.toStructure)
    (A := fun i a => atomicTable (M i).val a = true)
    (fun i => TauCeti.RelationalConfiguration.mem_modelsOfTheory.mp (M i).property)
    (fun i => atomicTable_correct (M i).val) h

universe u

/-- The prime auxiliary structure has a computable copy with a computable
elementary diagram. We obtain it by decoding the computable prime graph. -/
theorem theory_computable_prime :
    ∃ (M : lang.Structure ℕ) (A : Atom → Prop), letI := M
      ℕ ⊨ theory ∧ Correct A ∧ ComputablePred A ∧ ElementaryDiagram M ∧
      PrimeModel.Candidate ℕ ∧
      ∀ (Y : Type u) [lang.Structure Y], Y ⊨ theory → Nonempty (ℕ ↪ₑ[lang] Y) := by
  obtain ⟨P,h,_,a,_⟩ := graphTheory_computable_prime.{0}
  let := Recovery.onCenters P.graph (enumerateCenters P)
  let := T2.decode lang P.graph
  have nc := enumerateCenters_numbers P
  have sm := Recovery.model nc P.satisfies
  have ha := computable_recovery P h
  have corr : @Correct (graphRecovery P).val.toStructure
      (fun a => atomicTable (graphRecovery P).val a = true) := atomicTable_correct _
  rw [graphRecovery_toStructure] at corr
  have candidate := PrimeModel.Candidate.map a (Recovery.iso nc).symm ((model_iff _).mp sm)
  exact ⟨_,_,sm,corr,ha,elementaryDiagram sm corr ha,candidate,
    fun _ _ => candidate.elementaryEmbedding⟩

end VCSimpler.FO.Auxiliary
