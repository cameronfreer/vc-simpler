module

public import VCSimpler.FO.FaceUnionPatch
public import VCSimpler.FO.FaceUnionCodes
public import VCSimpler.FO.FaceUnionDiagram
public import VCSimpler.FO.FaceUnionData

/-! # Pasting finitely many completed faces along their common pieces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}

variable {ι : Type} {S : Finset ι} {F : ι → Patch X J}

/-- The two numbering systems on the shared pieces may differ.
Codes compare the predecessor sets without choosing a common numbering. -/
structure Overlap (p q : Patch X J) : Prop where
  part : p.T.data.part (p.pts ∩ q.pts)
  same : Union.SameOn p.T.data q.T.data (p.pts ∩ q.pts)
  mark : ∀ x ∈ p.pts, x ∈ q.pts → p.mark x = q.mark x
  piece : ∀ u ∈ p.I, ∀ v ∈ q.I, p.code u = q.code v →
    p.T.cell u = q.T.cell v ∧ (p.T.pred u).image p.code = (q.T.pred v).image q.code
  shared : ∀ x ∈ p.pts, x ∈ q.pts → ∃ u ∈ p.I, ∃ v ∈ q.I,
    p.code u = q.code v ∧ x ∈ p.T.cell u

/-- A common diagram, before computing the entries on mixed subsets. -/
structure Pasting (S : Finset ι) (F : ι → Patch X J) where
  T : Diagram ℕ X
  I : Finset ℕ
  n : ℕ
  f : Fin n ↪ X
  mark : X → Mark J
  code : ℕ → X
  e : ι → ℕ ↪ ℕ
  inj : Set.InjOn code ↑I
  used : I = S.biUnion (fun i => (F i).I.map (e i))
  ideal : T.Ideal I
  points : univ.map f = S.biUnion (fun i => (F i).pts)
  closed : InterClosed T.data.part
  unused : ∀ j ∉ I, T.cell j = ∅ ∧ T.pred j = ∅
  parts : ∀ A, T.data.part A ↔ (A = S.biUnion (fun i => (F i).pts) ∨
    ∃ i ∈ S, A ⊆ (F i).pts ∧ (F i).T.data.part A)
  inside : ∀ i ∈ S, (F i).Inside T (labels (mark ∘ f) f) (e i)
  marks : ∀ i ∈ S, ∀ x ∈ (F i).pts, (F i).mark x = mark x
  codes : ∀ i ∈ S, ∀ u ∈ (F i).I, code (e i u) = (F i).code u

omit [DecidableEq X] in
private theorem listing (A : Finset X) : ∃ f : Fin A.card ↪ X, univ.map f = A := by
  let f := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  refine ⟨f,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact (A.equivFin.symm i).property
  · intro hx
    exact mem_map.mpr ⟨A.equivFin ⟨x,hx⟩,mem_univ _,by simp [f]⟩

/-- No comparison on diagrams involving three or more faces is required. -/
theorem paste [Nonempty X] (o : ∀ i ∈ S, ∀ j ∈ S, Overlap (F i) (F j)) :
    Nonempty (Pasting S F) := by
  obtain ⟨e,code,same,codes,inj⟩ := exists_union_codes_total S (fun i => (F i).I)
    (fun i => (F i).code) (fun i _ => (F i).inj)
  obtain ⟨p,closed,sa,parts⟩ := union_data S (fun i => (F i).T.data) (fun i => (F i).pts)
    (fun i _ => (F i).whole) (fun i _ => (F i).ready.closed)
    (fun i hi j hj => (o i hi j hj).part) (fun i hi j hj => (o i hi j hj).same)
  have agree : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ (F i).I, ∀ v ∈ (F j).I, e i u = e j v →
      (F i).T.cell u = (F j).T.cell v ∧
      ((F i).T.pred u).map (e i) = ((F j).T.pred v).map (e j) := by
    intro i hi j hj u hu v hv eq
    obtain ⟨cell,d⟩ := (o i hi j hj).piece u hu v hv ((same i hi j hj u hu v hv).mp eq)
    refine ⟨cell,?_⟩
    ext k
    rw [mem_map,mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb,h⟩ := mem_image.mp (d ▸ mem_image_of_mem (F i).code ha :
        (F i).code a ∈ ((F j).T.pred v).image (F j).code)
      exact ⟨b,hb,((same i hi j hj a ((F i).ideal hu ha) b ((F j).ideal hv hb)).mpr h.symm).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,ha,h⟩ := mem_image.mp (d.symm ▸ mem_image_of_mem (F j).code hb :
        (F j).code b ∈ ((F i).T.pred u).image (F i).code)
      exact ⟨a,ha,(same i hi j hj a ((F i).ideal hu ha) b ((F j).ideal hv hb)).mpr h⟩
  obtain ⟨U,data,ideal,unused,pieces⟩ := union_diagram S (fun i => (F i).T)
    (fun i => (F i).I) e p (fun i _ => (F i).ideal) agree (by
      intro i hi j hj x xi xj
      obtain ⟨u,hu,v,hv,eq,hx⟩ := (o i hi j hj).shared x xi xj
      exact ⟨u,hu,v,hv,(same i hi j hj u hu v hv).mpr eq,hx⟩)
  obtain ⟨m,marks⟩ := paste_marks S (fun i => (F i).pts) (fun i => (F i).mark)
    (fun i hi j hj => (o i hi j hj).mark)
  obtain ⟨f,hf⟩ := listing (S.biUnion fun i => (F i).pts)
  subst p
  refine ⟨⟨U,_,_,f,m,code,e,inj,rfl,ideal,hf,closed,unused,parts,?_,marks,codes⟩⟩
  intro i hi
  refine ⟨fun u hu => (pieces i hi u hu).1,fun u hu => (pieces i hi u hu).2,sa i hi,?_⟩
  apply labels_coincide (a := (F i).mark) (b := m) (f := (F i).f) (g := f)
  · rw [(F i).points]
  · rw [hf]; exact subset_biUnion_of_mem (fun j => (F j).pts) hi
  exact marks i hi

end
end VCSimpler.FO.Unsigned.FaceBoundary
