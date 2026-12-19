module

public import VCSimpler.FO.FaceTransportStep

/-! # Reindexing invariance of grades and rows

Preserves.solutions compares arbitrary solutions of the local choice
rules. Preserves.within transports the numerical table into a larger
ideal of another diagram. No ordering on points or indices is required.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section

variable {ι κ X Y : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq X] [DecidableEq Y]
  {D : Diagram ι X} {E : Diagram κ Y} {I Q : Finset ι} {j : ι}
  {f : X ↪ Y} {e : ι ↪ κ} {B A C U V : Finset X}
variable {J K : Type} {L : Records X J} {M : Records Y K}
variable {R : Family ι X} {S : Family κ Y}

theorem Preserves.solutions (h : Preserves D E L M I e f)
    (a : Solution D L I R) (c : Solution E M (I.map e) S) (b : B ⊆ D.carrier I) :
    push f (R I B) = S (I.map e) (B.map f) := by
  induction I using Finset.strongInductionOn generalizing B with
  | _ I ih =>
    have old (Q) (hq : D.Ideal Q) (lt : Q ⊂ I) :
        push f (R Q (B ∩ D.carrier Q)) = S (Q.map e) ((B ∩ D.carrier Q).map f) :=
      ih Q lt (h.sub hq lt.1) (a.sub hq lt.1)
        (c.sub ((h.ideal_iff lt.1).mp hq) (map_subset_map.mpr lt.1)) inter_subset_right
    by_cases early : ∃ z, Early D L I B z
    · rw [a.record b early,c.record (h.small b) ((h.early B).mp early),
        push_clip,h.guide,h.grade]
    by_cases full : D.core I B = I
    · exact h.active_core a c b old full early
    obtain ⟨j,mx,eq⟩ := inactive_max a.coherent a.ideal full
    exact h.erase_step a c b mx eq (old _ mx.2 (erase_ssubset mx.1))

theorem Solution.unique (a : Solution D L I R) {T : Family ι X} (c : Solution D L I T)
    (b : B ⊆ D.carrier I) : R I B = T I B := by
  let i := Function.Embedding.refl ι
  let f := Function.Embedding.refl X
  have same (r : Seq X) : push f r = r := by funext t; simp [f]
  have h : Preserves D D L L I i f := by
    refine ⟨⟨a.ideal,by simp [i],by simp [f,i],by simp [f]⟩,by simp [f],by simp [f],?_⟩
    constructor <;> intro z _ <;> exact ⟨z,by simp [f],by rw [same]; simp [f]⟩
  have ct : Solution D L (I.map i) T := by simpa [i] using c
  simpa only [same,i,f,map_refl] using h.solutions a ct b

theorem Preserves.schedules (h : Preserves D E L M I e f)
    (a : Prepared D L I) (c : Prepared E M (I.map e)) (b : B ⊆ D.carrier I) :
    push f (schedule D L I B) = schedule E M (I.map e) (B.map f) :=
  h.solutions a.solution c.solution b

theorem entry_push (f : X ↪ Y) (k : ℕ) (r : Seq X) (x : X) :
    entry k (push f r) (f x) = entry k r x := by
  simp only [entry,push_apply,mem_map']

theorem Preserves.values (h : Preserves D E L M I e f)
    (a : Prepared D L I) (c : Prepared E M (I.map e)) (b : B ⊆ D.carrier I) (x : X) :
    value D L I B x = value E M (I.map e) (B.map f) (f x) := by
  change entry (D.grade I B) (schedule D L I B) x =
    entry (E.grade (I.map e) (B.map f)) (schedule E M (I.map e) (B.map f)) (f x)
  rw [← h.schedules a c b,← h.grade,entry_push]

/-- The image may be strictly inside the larger ideal. Only the image
has to agree on the input data. -/
theorem Preserves.within (h : Preserves D E L M I e f)
    (a : Prepared D L I) {T : Finset κ} (c : Prepared E M T)
    (it : I.map e ⊆ T) (b : B ⊆ D.carrier I) :
    D.grade I B = E.grade T (B.map f) ∧
    ∀ x, value D L I B x = value E M T (B.map f) (f x) := by
  refine ⟨h.grade_within c.ideal it b,fun x => ?_⟩
  rw [value_within c.ready c.labels c.ideal c.roots h.imageIdeal it (h.small b)]
  exact h.values a (c.sub h.imageIdeal it) b x

/-- Reindex the actual §2 plan with the hypotheses used in gluing. -/
theorem Preserves.plans (h : Preserves D E L M I e f)
    (a : D.Ready) (l : L.OnCells D) (rl : Roots D L I)
    (c : E.Ready) (m : M.OnCells E) (rr : Roots E M (I.map e)) (b : B ⊆ D.carrier I) :
    push f (plan D L I B) = plan E M (I.map e) (B.map f) :=
  h.schedules ⟨a,l,h.ideal,rl⟩ ⟨c,m,h.imageIdeal,rr⟩ b

/-- Numerical rows of the shared plan transport into any larger ideal
containing the image. No additional condition on choices is needed. -/
theorem Preserves.rows (h : Preserves D E L M I e f) {T : Finset κ}
    (a : D.Ready) (l : L.OnCells D) (rl : Roots D L I)
    (c : E.Ready) (m : M.OnCells E) (ht : E.Ideal T) (rr : Roots E M T)
    (it : I.map e ⊆ T) (b : B ⊆ D.carrier I) (x : X) :
    SupportRow.row D L I B x = SupportRow.row E M T (B.map f) (f x) :=
  (h.within ⟨a,l,h.ideal,rl⟩ ⟨c,m,ht,rr⟩ it b).2 x

end
end VCSimpler.FO.Unsigned.FaceTransport
