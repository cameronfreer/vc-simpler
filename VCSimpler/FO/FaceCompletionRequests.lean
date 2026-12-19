module

public import VCSimpler.FO.FaceCompletionAttach

/-! # Descending-size request completion with a record of every piece

We use the finite codes from the proof of `Completion.descend`, carrying
the stronger `Built` conclusion through every batch.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}

private abbrev Code (P : Stage J) :=
  Σ a : Fin P.n, Σ A : Data (Fin a.val), Σ d : Fin P.n, Σ D : Data (Fin d.val),
    Embedding A P.p × Embedding A D

attribute [local instance] AdmissionSearch.embeddings

private def Active (b : ℕ) : Code P → Prop
  | ⟨_,A,d,D,i,_⟩ => Admissible D ∧ D.grade univ = A.grade univ ∧ d.val < b ∧
      ∃ E, P.p.part E ∧ E.card < P.n ∧ E.card = b ∧ i.range ⊆ E

private def Met (k : Keep P Q) : Code P → Prop
  | ⟨_,_,_,D,i,j⟩ => ∃ f : Embedding D Q.p, ∀ x, f (j x) = k.f (i x)

private theorem batch (P : Stage J) (large : 1 < P.n) (b : ℕ) (s : Finset (Code P)) :
    ∃ Q, ∃ (k : Keep P Q), Built k ∧ k.Old b ∧ ∀ r ∈ s, Active b r → Met k r := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨P, Keep.refl P, .refl _, fun E he lt _ => ⟨E,he,lt,by simp [Keep.refl]⟩, by simp⟩
  | @insert r s _ ih =>
    obtain ⟨Q,k,built,old,done⟩ := ih
    by_cases act : Active b r
    · obtain ⟨a,A,d,D,i,j⟩ := r
      obtain ⟨hd,same,sm,E,_,lt,sz,_⟩ := act
      obtain ⟨R,g,ext,prev,f,hf⟩ := request (large.trans_le k.le) (E.map k.f)
        (by simpa using lt.trans_le k.le) (k.push i a.isLt) (by simpa [sz] using sm) hd j same
      rw [card_map, sz] at prev
      refine ⟨R,k.trans g,built.trans ext,old.trans prev,?_⟩
      intro t ht ha
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨f,hf⟩
      · obtain ⟨a',A',d',D',i',j'⟩ := t
        obtain ⟨u,hu⟩ := done _ h ha
        exact ⟨g.push u (d'.isLt.trans_le k.le), fun x => congrArg g.f (hu x)⟩
    · exact ⟨Q,k,built,old,fun t ht ha => done t ((mem_insert.mp ht).resolve_left
        (fun eq => act (eq ▸ ha))) ha⟩

theorem descend (large : 1 < P.n) {b : ℕ} (h : Above P (b+1)) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ Above Q b := by
  have : Finite (Code P) := by unfold Code; infer_instance
  let _ := Fintype.ofFinite (Code P)
  obtain ⟨Q,k,built,old,done⟩ := batch P large b univ
  refine ⟨Q,k,built,?_⟩
  intro E he lt ge a d A i sub D sm hd j same
  obtain ⟨U,hu,lu,rfl⟩ := old E he lt ge
  rw [card_map] at ge sm
  have ai : a < P.n := by
    have ha := card_le_card sub
    rw [Embedding.card_range, card_map] at ha
    exact ha.trans_lt lu
  obtain ⟨u,eq⟩ := k.pull i (sub.trans (map_subset_map.mpr (subset_univ U))) ai
  have su : u.range ⊆ U := by
    have e : u.toEmbedding.trans k.f = i.toEmbedding := Function.Embedding.ext eq
    apply (map_subset_map (f := k.f)).mp
    rw [Embedding.range, map_map, e]
    exact sub
  rcases ge.eq_or_lt with sz | gt
  · let r : Code P := ⟨⟨a,ai⟩,A,⟨d,sm.trans lu⟩,D,u,j⟩
    obtain ⟨f,hf⟩ := done r (mem_univ _) ⟨hd,same,sz.symm ▸ sm,U,hu,lu,sz.symm,su⟩
    exact ⟨f,fun x => (hf x).trans (eq x)⟩
  · obtain ⟨f,hf⟩ := h U hu lu gt u su sm hd j same
    exact ⟨k.push f (sm.trans lu),fun x => (congrArg k.f (hf x)).trans (eq x)⟩

theorem completeAbove (large : 1 < P.n) (b : ℕ) (h : Above P b) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ Admissible Q.p := by
  induction b generalizing P with
  | zero =>
    exact ⟨P,Keep.refl P,.refl _,admissible_iff.mpr ⟨P.laws,P.proper,
      fun E he lt _ _ _ i sub _ sm _ hd j same => h E he lt (Nat.zero_le _) i sub sm hd j same⟩⟩
  | succ b ih =>
    obtain ⟨Q,k,built,hq⟩ := descend large h
    obtain ⟨R,g,ext,hr⟩ := ih (large.trans_le k.le) hq
    exact ⟨R,k.trans g,built.trans ext,hr⟩

theorem complete (P : Stage J) (large : 1 < P.n) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ Admissible Q.p :=
  completeAbove large P.n fun _ _ lt ge => False.elim (lt.not_ge ge)


end
end VCSimpler.FO.Unsigned.FaceCompletion
