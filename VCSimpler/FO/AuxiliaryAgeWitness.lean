module

public import VCSimpler.FO.AuxiliaryAgeCopy
public import VCSimpler.FO.GraphOrbits

/-! # Forcing an existential auxiliary condition at the owner of a named vertex -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

open GraphAge GraphAge.Diagram

def Models (G : SimpleGraph V) : Prop := letI := HubFormulas.model G; V ⊨ graphTheory

def Label (G : SimpleGraph V) (x : V) (φ : lang.BoundedFormula Empty 1) : Prop :=
  letI := T2.decode lang G
  ∃ z : Center G, Anchored G x z ∧ φ.Realize default ![z]

def Forces (d : GraphAge.Diagram (Fin n)) (j : Fin n) (φ : lang.BoundedFormula Empty 1) : Prop :=
  ∀ {W : Type} (H : SimpleGraph W), Models H → ∀ y : Fin n → W,
    (letI := HubFormulas.model H; d.Occurs y) → Label H (y j) φ

def Over (d : GraphAge.Diagram (Fin n)) (g : SimpleGraph (Fin n)) : Prop :=
  ∀ i j, d.graph.Adj (d.root i) (d.root j) ↔ g.Adj i j

variable {φ : lang.BoundedFormula Empty 1}

theorem label_present {X : Type} [lang.Structure X] [Infinite X] {u : X → V}
    (p : Presents G u (reports lang X)) {a : V} {z : X}
    (h : Anchored G a (p.center z)) (r : φ.Realize default ![z]) : Label G a φ := by
  let := T2.decode lang G
  let e : X ≃[lang] Center G :=
    { toEquiv := p.center
      map_fun' := fun {_} f => isEmptyElim f
      map_rel' := by
        intro k R x
        let := HubFormulas.model G
        change (T2.literal R true).Realize (u ∘ x) ↔ _
        simp [T2.read p] }
  refine ⟨p.center z,h,?_⟩
  have he := (StrongHomClass.realize_boundedFormula e φ (v := default) (xs := ![z])).mpr r
  rw [Subsingleton.elim (e ∘ (default : Empty → X)) default,
    show e ∘ ![z] = ![p.center z] by funext i; fin_cases i; rfl] at he
  exact he

private def embedding (f : G ↪g H) :
    letI := HubFormulas.model G
    letI := HubFormulas.model H
    V ↪[HubFormulas.lang] W := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  refine { toEmbedding := f.toEmbedding, map_fun' := fun {_} a => (nomatch a), map_rel' := ?_ }
  intro k R x
  cases R
  exact f.map_rel_iff

private theorem finite_matrix (p : T2.Matrix (Fin 1)) (z : V)
    (h : p.Holds G ![z]) :
    ∃ S : Set V, S.Finite ∧ ∀ B : Set V, S ⊆ B → ∀ hz : z ∈ B,
      ∀ {W : Type} (H : SimpleGraph W) (f : G.induce B ↪g H), p.Holds H ![f ⟨z,hz⟩] := by
  let := HubFormulas.model G
  obtain ⟨w,hw⟩ := h
  refine ⟨Set.range w,Set.finite_range w,?_⟩
  intro B sub hz W H f
  let := HubFormulas.model (G.induce B)
  let := HubFormulas.model H
  let u : p.Vars → B := fun i => ⟨w i,sub (Set.mem_range_self i)⟩
  let v : Fin 1 → B := ![⟨z,hz⟩]
  have lift (g : B → V) (eq : g = Subtype.val) :
      g ∘ Sum.elim v u = Sum.elim ![z] w := by
    subst g
    funext i
    cases i with
    | inl i => fin_cases i; rfl
    | inr i => rfl
  have ok := (p.qf.realize_embedding (embedding (SimpleGraph.Embedding.induce (G := G) B))
    (v := Sum.elim v u) (xs := default)).mp (by
      change BoundedFormula.Realize p.body (Subtype.val ∘ Sum.elim v u) (Subtype.val ∘ (default : Fin 0 → B))
      rw [lift _ rfl,Subsingleton.elim (Subtype.val ∘ (default : Fin 0 → B)) default]
      exact hw)
  have out := (p.qf.realize_embedding (embedding f) (v := Sum.elim v u) (xs := default)).mpr ok
  have eq : embedding f ∘ Sum.elim v u = Sum.elim ![f ⟨z,hz⟩] (f ∘ u) := by
    funext i
    cases i with
    | inl i => fin_cases i; rfl
    | inr i => rfl
  rw [eq,Subsingleton.elim (embedding f ∘ (default : Fin 0 → B)) default] at out
  exact ⟨_,out⟩

theorem force [Nonempty V] (m : Models G) (a : Fin n ↪ V) (j : Fin n)
    (ex : φ.IsExistential) (h : Label G (a j) φ) :
    ∃ d : Age graphTheory (Fin n), Over d.val (G.comap a) ∧ Forces d.val j φ := by
  let := HubFormulas.model G
  let := T2.decode lang G
  have hm : V ⊨ graphTheory := m
  obtain ⟨z,hz,r⟩ := h
  obtain ⟨p,hp⟩ := T2.existential_matrix ex
  have signs : T2.Signs lang G := T2.signs_of_model theory G ((TriangleGraph.model_iff theory G).mp m).2.1
  let q := (T2.centers 1).combine p true
  have ok : q.Holds G ![z.val] := by
    unfold q
    rw [T2.Matrix.holds_and,T2.holds_centers]
    refine ⟨fun i => by fin_cases i; exact z.property,?_⟩
    have t := (hp.holds G signs ![z]).mpr r
    rwa [show Subtype.val ∘ ![z] = ![z.val] by funext i; fin_cases i; rfl] at t
  obtain ⟨S,fin,keep⟩ := finite_matrix q z.val ok
  let B := insert z.val (Set.range a ∪ S)
  have fb : B.Finite := ((Set.finite_range a).union fin).insert _
  let _ := fb.fintype
  let t := Fintype.equivFin B
  let root : Fin n ↪ B := ⟨fun i => ⟨a i,.inr (.inl (Set.mem_range_self i))⟩,
    fun _ _ eq => a.injective (congrArg Subtype.val eq)⟩
  let d : GraphAge.Diagram (Fin n) := ⟨_,(G.induce B).comap t.symm,root.trans t.toEmbedding⟩
  have occ : d.Occurs a := ⟨t.symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => congrArg Subtype.val (t.symm_apply_apply (root i)),fun _ _ => Iff.rfl⟩
  refine ⟨⟨d,graphTheory.typeOf a,(mem_types graphTheory d a).mpr occ⟩,?_,?_⟩
  · intro i k
    change (G.induce B).Adj (t.symm (t (root i))) (t.symm (t (root k))) ↔ _
    rw [t.symm_apply_apply,t.symm_apply_apply]
    rfl
  intro W H mh y hy
  let := HubFormulas.model H
  let := T2.decode lang H
  obtain ⟨f,hf,edges⟩ := hy
  have adj (b c : B) : H.Adj (f (t b)) (f (t c)) ↔ (G.induce B).Adj b c := by
    have e := edges (t b) (t c)
    change H.Adj (f (t b)) (f (t c)) ↔ (G.induce B).Adj (t.symm (t b)) (t.symm (t c)) at e
    rwa [t.symm_apply_apply,t.symm_apply_apply] at e
  let F : G.induce B ↪g H := ⟨t.toEmbedding.trans f,fun {b c} => adj b c⟩
  let Z : B := ⟨z.val,.inl rfl⟩
  have out := keep B (fun _ h => .inr (.inr h)) Z.property H F
  obtain ⟨own,truth⟩ := (T2.Matrix.holds_and _ _ _ _).mp out
  let w : Center H := ⟨F Z,(T2.holds_centers _ _).mp own 0⟩
  refine ⟨w,?_,?_⟩
  · rw [← hf j]
    rcases hz with e | e
    · exact .inl (congrArg F (show Z = root j from Subtype.ext e))
    · exact .inr ((adj Z (root j)).mpr e)
  · have sh : T2.Signs lang H := T2.signs_of_model theory H ((TriangleGraph.model_iff theory H).mp mh).2.1
    apply (hp.holds H sh ![w]).mp
    rw [show Subtype.val ∘ ![w] = ![F Z] by funext i; fin_cases i; rfl]
    exact truth

end VCSimpler.FO.Auxiliary.AgeProof
