module

public import VCSimpler.ExactRequests
public import VCSimpler.Stage

/-! # Reading stages on the fixed coded domain

Chart predicates supply the geometry and tables at every stage. A lift adds
only a stamp function. Requests quantify over indexed extensions with the
root coordinates first, exactly as in the sentence.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace VCSimpler

namespace Chart

abbrev base {ξ : Ordinal.{0}} {n} (D : Chart (Fin n) ξ) : BaseChart n := ⟨D.tables, D.legal⟩

def allTop {n} (d : BaseChart n) : Chart (Fin n) 0 where
  tables := d.val
  legal := d.property
  label _ := none
  visible _ := rfl
  blocks _ h := (not_lt_of_ge bot_le h).elim

theorem label_zero {n} (D : Chart (Fin n) 0) (i : Fin n) : D.label i = none := by
  have h := D.visible i
  cases he : D.label i with
  | none => rfl
  | some s => rcases s with ⟨β,m⟩; simp [he, Stamp.project] at h

end Chart

namespace Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M]

structure Lawful (ξ : Ordinal.{0}) (l : M → Stamp) : Prop where
  infinite : Infinite M
  covers : SentenceInf.Realize Coding.covers M
  visible (x : M) : (l x).project ξ = l x
  blocks {n} (d : BaseChart n) (xs : Fin n → M) (hd : Names d xs) (β : Ordinal.{0}) :
    β < ξ → d.val.Lawful (startingMask (l ∘ xs) β) (fun i => (l (xs i)).offset β)

def Receives (ξ : Ordinal.{0}) (l : M → Stamp) : Prop :=
  ∀ n (a : BaseChart n) k (D : Chart (Fin (n+k)) ξ),
    a.Fits D.base (Fin.castAdd k) →
    D.tables.MinimalOver (finalTop D.label) (Finset.univ.image (Fin.castAdd k)) →
    ∀ xs : Fin n → M, Names a xs → (∀ i, l (xs i) = D.label (Fin.castAdd k i)) →
      ∃ ys : Fin k → M, Names D.base (Fin.append xs ys) ∧
        ∀ i, l (Fin.append xs ys i) = D.label i

def Receiver (ξ : Ordinal.{0}) (l : M → Stamp) := Lawful ξ l ∧ Receives ξ l

theorem lawful_project {ξ η : Ordinal.{0}} {l : M → Stamp} (h : Lawful ξ l) (he : η ≤ ξ) :
    Lawful η (fun x => (l x).project η) := by
  refine ⟨h.infinite, h.covers, fun x => Stamp.project_project le_rfl _, ?_⟩
  intro n d xs hx β hβ
  have hm : startingMask ((fun x => (l x).project η) ∘ xs) β = startingMask (l ∘ xs) β := by
    ext i
    simp only [startingMask, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Stamp.present_project hβ]
  simpa only [hm, Stamp.offset_project hβ] using h.blocks d xs hx β (hβ.trans_le he)

/-- The base of the hierarchy is precisely the countable-model sentence on its
fixed carrier. The equivalence also holds for carriers of any cardinality. -/
theorem receiver_zero_iff : Receiver 0 (fun _ : M => none) ↔ SentenceInf.Realize sentence M := by
  rw [Coding.realize_sentence]
  constructor
  · rintro ⟨law, recv⟩
    refine ⟨⟨law.infinite, realize_covers.mp law.covers⟩, ?_⟩
    intro n a k d hd xs hx
    have htop : finalTop (Chart.allTop d).label = Finset.univ := by
      ext; simp [finalTop, Chart.allTop]
    obtain ⟨ys, hys, _⟩ := recv n a k (Chart.allTop d) hd.1 (htop ▸ hd.2) xs hx (fun _ => rfl)
    exact ⟨ys, hys⟩
  · rintro ⟨⟨hinf, hcov⟩, req⟩
    refine ⟨⟨hinf, realize_covers.mpr hcov, fun _ => rfl, fun _ _ _ _ h => (not_lt_of_ge bot_le h).elim⟩, ?_⟩
    intro n a k D hf hm xs hx _
    have htop : finalTop D.label = Finset.univ := by ext; simp [finalTop, Chart.label_zero]
    obtain ⟨ys, hys⟩ := req n a k D.base ⟨hf, htop ▸ hm⟩ xs hx
    exact ⟨ys, hys, fun i => (D.label_zero i).symm⟩

end Reading
end VCSimpler
