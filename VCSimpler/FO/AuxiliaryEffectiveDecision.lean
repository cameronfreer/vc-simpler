module

public import VCSimpler.FO.TriangleEffectiveTestsTheory
public import VCSimpler.FO.TriangleEffectivePrenex

/-! # Deciding the auxiliary theory via its graph interpretation

A program produces both the source sentence and its translation. Completeness
lets us compare the two consequence relations in a single graph model.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDecision

open FirstOrder FirstOrder.Language EffectiveSearch
open TriangleGraph (Owner)
open TriangleGraph.EffectiveTests (Emits emits_total)
open TriangleGraph.EffectiveTests.Translate
open scoped EffectiveSearch.Graph
open scoped EffectiveDiagram

theorem consequence_iff {φ : lang.Sentence} {ψ : HubFormulas.lang.Sentence} (h : Emits φ ψ) :
    theory ⊨ᵇ φ ↔ graphTheory ⊨ᵇ ψ := by
  obtain ⟨M⟩ := graph_satisfiable
  obtain ⟨G, e, _⟩ := TriangleGraph.models_are_graphs theory M M.is_model
  have transfer (V : Type) (H : SimpleGraph V) (t : letI := HubFormulas.model H; V ⊨ graphTheory) :
      theory ⊨ᵇ φ ↔ graphTheory ⊨ᵇ ψ := by
    let := HubFormulas.model H
    let := TriangleGraph.T2.decode lang H
    let X := {x // Owner H x}
    have m : V ⊨ graphTheory := t
    have a : X ⊨ theory := (TriangleGraph.decode_model theory H m).1
    have : Infinite X := infinite X a
    let := Infinite.nonempty X
    have : Nonempty V := ⟨(Classical.arbitrary X).val⟩
    rw [← theory_isComplete.realize_sentence_iff φ X,
      ← graphTheory_isComplete.realize_sentence_iff ψ V, h.correct H]
    have own (v : V) : Owner H v ↔ ∃ x : X, v = x.val :=
      ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,fun ⟨x,hx⟩ => hx.symm ▸ x.property⟩
    exact (TriangleGraph.T2.realize_sentence Subtype.val_injective own (fun _ _ => Iff.rfl) φ).symm
  refine transfer M G ?_
  rw [e]
  exact M.is_model

theorem re_of_graph (h : REPred (consequences graphTheory)) :
    REPred (consequences theory) := by
  have closed : PrimrecPred fun p => (output p).1 = 0 :=
    Primrec.eq.comp (Primrec.fst.comp prim_output) (.const _)
  let valid : Set Program := {p | (output p).1 = 0 ∧ consequences graphTheory (output p).2.2}
  have ok : REPred (· ∈ valid) := closed.computablePred.to_re.and
    (h.comp (Primrec.snd.comp (Primrec.snd.comp prim_output)).to_comp)
  apply ((Primrec.fst.comp (Primrec.snd.comp prim_output)).to_comp.rePred_mem_image ok).of_eq
  intro x
  constructor
  · rintro ⟨p,⟨a,ψ,b,hψ⟩,rfl⟩
    have e : output p = (0,(output p).2.1,ψ.code) := Prod.ext a (Prod.ext rfl b.symm)
    have k := output_sound p
    rw [e] at k
    obtain ⟨φ,_,c,_,_⟩ := k
    change φ.code = (output p).2.1 at c
    exact ⟨φ, c, (consequence_iff (φ := φ) (ψ := ψ) ⟨p, by rw [c]; exact e⟩).mpr hψ⟩
  · rintro ⟨φ,rfl,hφ⟩
    obtain ⟨ψ,hψ⟩ := emits_total φ
    obtain ⟨p,e⟩ := hψ
    refine ⟨p,⟨by rw [e],ψ,by rw [e],?_⟩,by simp [e]⟩
    exact (consequence_iff ⟨p,e⟩).mp hφ

theorem computable_queries {α : Type} [Primcodable α]
    (h : REPred (consequences graphTheory)) (f : α → lang.Sentence)
    (hf : Computable fun i => (f i).code) :
    ComputablePred fun i => theory ⊨ᵇ f i :=
  computable_family theory_isComplete (re_of_graph h) f hf

open Encodable Denumerable

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (k : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  refine le_trans (b := Nat.pair c b) ?_ ?_
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases k.eq_or_lt with rfl | k
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right c k).le

private def bound (b m : ℕ) : ℕ :=
  Nat.rec 0 (fun _ x => Nat.pair b x + 1) m

private theorem list_bound {α : Type} [Encodable α] {l : List α} {b m : ℕ}
    (hl : l.length ≤ m) (h : ∀ i ∈ l, encode i ≤ b) : encode l ≤ bound b m := by
  induction m generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact le_rfl
  | succ m ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons a l =>
      obtain ⟨ha,h⟩ := List.forall_mem_cons.mp h
      exact Nat.succ_le_succ (pair_mono ha (ih (Nat.le_of_succ_le_succ hl) h))

private theorem prim_bound : Primrec₂ bound :=
  Primrec.nat_rec' (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => Nat.pair p.1 q.2 + 1)
    Primrec.snd (.const 0)
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp .fst)
      (Primrec.snd.comp .snd))).to₂

private def size (x : ℕ) : ℕ :=
  let l := ofNat (List ℕ) x.unpair.2
  x.unpair.1 + l.length + l.sum

private theorem prim_size : Primrec size :=
  let l := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.list_length.comp l)) (Primrec.list_sum l)

private def limit (b : ℕ) : ℕ :=
  bound (Nat.pair 4 (Nat.pair b (Nat.pair (Nat.pair b b) (bound b b)))) b

private theorem prim_limit : Primrec limit :=
  prim_bound.comp (Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp .id
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp .id .id) (prim_bound.comp .id .id)))) .id

private theorem bounded {n : ℕ} (φ : EffectiveDiagram.Form n) :
    ∃ p, encode p ≤ limit (size φ.code) ∧ (output p).1 = n ∧ (output p).2.1 = φ.code := by
  have eq : size φ.code = cost φ := by simp [size,cost]
  obtain ⟨p,c,h,l,k⟩ := compile_bounded φ _ eq.ge
  refine ⟨p,list_bound (l.trans ?_) ?_,by simp [output,h,peek]⟩
  · rw [eq,cost]; omega
  · intro o ho
    obtain ⟨a,b,d,e,f,g⟩ := k o ho
    exact pair_mono a (pair_mono b (pair_mono (pair_mono d e) (list_bound f g)))

private def programOutput (m : ℕ) := output (ofNat Program m)

/-- Select the graph output of the least program code matching both the
arity and the source code. Invalid inputs have no matching program. -/
private def translate? (n x : ℕ) : Option ℕ :=
  ((List.range (limit (size x) + 1)).find? fun m =>
    (programOutput m).1 == n && (programOutput m).2.1 == x).map fun m => (programOutput m).2.2

private theorem prim_translate? : Primrec₂ translate? := by
  have hf : Primrec programOutput := prim_output.comp (Primrec.ofNat Program)
  have hr : Primrec fun p : ℕ × ℕ => List.range (limit (size p.2) + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (prim_limit.comp (prim_size.comp .snd)))
  have hp : Primrec₂ fun (p : ℕ × ℕ) (m : ℕ) =>
      (programOutput m).1 == p.1 && (programOutput m).2.1 == p.2 :=
    (Primrec.and.comp
      (Primrec.beq.comp ((Primrec.fst.comp hf).comp .snd) (Primrec.fst.comp .fst))
      (Primrec.beq.comp ((Primrec.fst.comp (Primrec.snd.comp hf)).comp .snd)
        (Primrec.snd.comp .fst))).to₂
  simp only [Primrec₂, translate?, List.find?_eq_getElem?_findIdx]
  exact Primrec.option_map (Primrec.list_getElem?.comp hr (Primrec.list_findIdx hr hp))
    ((Primrec.snd.comp (Primrec.snd.comp hf)).comp .snd).to₂

private theorem translate?_complete {n : ℕ} (φ : EffectiveDiagram.Form n) :
    (translate? n φ.code).isSome := by
  obtain ⟨p,b,h⟩ := bounded φ
  simp only [translate?, Option.isSome_map, List.find?_isSome, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨encode p, Nat.lt_succ_of_le b, by simpa only [programOutput, ofNat_encode] using h⟩

/-- Translate an auxiliary formula with `n` parameter slots into a graph
formula, returning zero if the input is not a formula of this arity. -/
@[no_expose] def translateCode (n x : ℕ) : ℕ := (translate? n x).getD 0

theorem prim_translateCode : Primrec₂ translateCode :=
  (Primrec.option_getD.comp (prim_translate?.comp .fst .snd) (.const 0)).to₂

private theorem translateCode_sound {n x : ℕ} (h : (translate? n x).isSome) :
    Good (n,x,translateCode n x) := by
  rw [translate?, Option.isSome_map, Option.isSome_iff_exists] at h
  obtain ⟨m,hm⟩ := h
  have matchCode := List.find?_some hm
  simp only [Bool.and_eq_true, beq_iff_eq] at matchCode
  let p := ofNat Program m
  have e : output p = (n,x,translateCode n x) := by
    rw [translateCode, translate?, hm]
    exact Prod.ext matchCode.1 (Prod.ext matchCode.2 rfl)
  rw [← e]
  exact output_sound p

theorem translateCode_correct {n : ℕ} (φ : EffectiveDiagram.Form n) :
    Good (n,φ.code,translateCode n φ.code) :=
  translateCode_sound (translate?_complete φ)

/-- The syntactic test rejects malformed inputs even for the auxiliary
signature with symbols of unbounded arity. -/
theorem prim_form : PrimrecPred fun p : ℕ × ℕ =>
    ∃ φ : EffectiveDiagram.Form p.1, φ.code = p.2 := by
  apply (Primrec.eq.comp (Primrec.option_isSome.comp (prim_translate?.comp .fst .snd))
    (.const true)).of_eq
  rintro ⟨n,x⟩
  dsimp only
  constructor
  · intro h
    obtain ⟨φ,_,c,_⟩ := translateCode_sound (n := n) (x := x) h
    exact ⟨φ,c⟩
  · rintro ⟨φ,rfl⟩
    exact translate?_complete φ

theorem prim_sentence : PrimrecPred fun x => ∃ φ : lang.Sentence, φ.code = x :=
  prim_form.comp ((Primrec.const 0).pair .id)

theorem decidable_of_graph (h : REPred (consequences graphTheory)) :
    ComputablePred (consequences theory) :=
  computable_codes theory_isComplete (re_of_graph h) prim_sentence.computablePred

end VCSimpler.FO.Auxiliary.EffectiveDecision
