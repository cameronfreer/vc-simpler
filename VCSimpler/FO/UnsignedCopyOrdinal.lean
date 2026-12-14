module

public import VCSimpler.FO.UnsignedCopyCap

/-! # Copying at a canonical ordinal cut

Use the small well-order of ordinals below ξ as the language of labels.
This makes the bound on requested rounds automatic.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels.Copy

open Finset UnsignedCode Union.Rounds
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J] {s : System X}
  {a d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)} {f : Fin a ↪ X}
  {m : X → Mark J} {S : Set J} {w : Fin d → Mark J} {i : UnsignedCode.Embedding A D}

open Ordinal

variable {ξ : Ordinal.{0}}

/-- Recode the retained portion of a stamp in a small type. -/
noncomputable def encode (ξ : Ordinal.{0}) : Stamp → Mark ξ.ToType
  | none => none
  | some (β,k) => if lt : β < ξ then some (ToType.mk ⟨β,lt⟩,k) else none

theorem encode_none (ξ : Ordinal.{0}) (z : Stamp) : encode ξ z = none ↔ z.Present ξ := by
  rcases z with _ | ⟨β,k⟩
  · simp [encode,Stamp.Present]
  by_cases h : β < ξ
  · simp [encode,h,Stamp.Present,h.not_ge]
  · simp [encode,h,Stamp.Present,le_of_not_gt h]

theorem encode_at (b : Set.Iio ξ) (z : Stamp) :
    (present (ToType.mk b) (encode ξ z) ↔ z.Present b.val) ∧
    time (ToType.mk b) (encode ξ z) = z.offset b.val := by
  rcases z with _ | ⟨β,k⟩
  · exact ⟨Iff.rfl,rfl⟩
  by_cases h : β < ξ
  · simp only [encode,dite_eq_left h,present,time,Stamp.Present,Stamp.offset,
      OrderIso.le_iff_le,(ToType.mk (o := ξ)).injective.eq_iff,Subtype.ext_iff]
    exact ⟨Iff.rfl,trivial⟩
  · have lt := b.property.trans_le (le_of_not_gt h)
    simp [encode,h,present,time,Stamp.Present,Stamp.offset,lt.le,lt.ne']

noncomputable def marks (s : System X) (ξ : Ordinal.{0}) : X → Mark ξ.ToType :=
  encode ξ ∘ s.label

theorem rem_marks (s : System X) (ξ : Ordinal.{0}) : rem (marks s ξ) = s.remaining ξ :=
  Set.ext fun x => (encode_none ξ (s.label x)).trans s.remaining_iff_present.symm

theorem start_marks (s : System X) (b : Set.Iio ξ) :
    start (marks s ξ) (ToType.mk b) = s.remaining b.val :=
  Set.ext fun x => (encode_at b (s.label x)).1.trans s.remaining_iff_present.symm

theorem time_marks (s : System X) (b : Set.Iio ξ) (x : X) :
    time (ToType.mk b) (marks s ξ x) = (s.label x).offset b.val :=
  (encode_at b (s.label x)).2

theorem legal_marks (s : System X) (ξ : Ordinal.{0}) (j : ξ.ToType) :
    s.Lawful (start (marks s ξ) j) (fun x => time j (marks s ξ x)) := by
  obtain ⟨b,rfl⟩ := ToType.mk.surjective j
  simp only [start_marks,time_marks]
  exact s.lawful_label _

theorem cut_of_active (active : ∀ β < ξ, s.Active (s.remaining β)) :
    Cut s (marks s ξ) Set.univ := by
  refine ⟨legal_marks s ξ,?_,?_,fun _ _ _ _ => Set.mem_univ _,fun _ _ _ _ => Set.mem_univ _⟩
  · intro j _
    obtain ⟨b,rfl⟩ := ToType.mk.surjective j
    rw [start_marks]
    exact active _ b.property
  · intro j _
    obtain ⟨b,rfl⟩ := ToType.mk.surjective j
    obtain ⟨x,d,dep⟩ := (s.active_iff b.val).mp (active _ b.property)
    let k : ℕ+ := ⟨d,s.departs_positive dep⟩
    refine ⟨x,k,?_⟩
    change encode ξ (s.label x) = _
    rw [(s.label_eq_some (d := k)).mpr dep,encode,dite_eq_left (show b.val < ξ from b.property)]

theorem canonical [Countable X] (le : ξ ≤ s.height) : Cut s (marks s ξ) Set.univ :=
  cut_of_active fun _ lt => s.height_spec.2 _ (lt.trans_le le)

theorem labelled_marks (s : System X) (ξ : Ordinal.{0}) (f : Fin a ↪ X) :
    Labelled (enumerate s.data f) (marks s ξ ∘ f) :=
  labelled_enum (legal_marks s ξ) f

variable {z : Fin d → Mark ξ.ToType}

/-- Lemma 3.10(a), with the actual canonical labels and the full
preservation and reflection conclusions of Realizes. -/
theorem case_a [Infinite X] [Countable X] (join : Prescribed ξ.ToType)
    (le : ξ ≤ s.height) (root : Realizes s (marks s ξ) A (z ∘ i) f)
    (adm : Admissible D) (lab : Labelled D z) (tie : Tie i z) :
    Receives s (marks s ξ) i f z :=
  equal join (canonical le) i adm lab (fun _ _ _ _ => Set.mem_univ _) root tie

/-- Lemma 3.10(b) and necessity of the cap on an actual copy. -/
theorem case_b [Infinite X] [Countable X] (join : Prescribed ξ.ToType)
    (le : ξ ≤ s.height) (root : Realizes s (marks s ξ) A (z ∘ i) f)
    (adm : Admissible D) (lab : Labelled D z) (high : s.K (s.remaining ξ) = ⊤) :
    Receives s (marks s ξ) i f z ↔ Cap s (marks s ξ) i f z :=
  iff_cap join (canonical le) root adm lab (fun _ _ _ _ => Set.mem_univ _) (by rwa [rem_marks])

/-- Both alternatives in the copying lemma, with the fixing equation
exposed for the next block match. -/
theorem at_cut [Infinite X] [Countable X] (join : Prescribed ξ.ToType)
    (le : ξ ≤ s.height) (root : Realizes s (marks s ξ) A (z ∘ i) f)
    (adm : Admissible D) (lab : Labelled D z)
    (condition : Tie i z ∨ s.K (s.remaining ξ) = ⊤ ∧ Cap s (marks s ξ) i f z) :
    ∃ g : Fin d ↪ X, Realizes s (marks s ξ) D z g ∧ ∀ x, g (i x) = f x := by
  rcases condition with tie | ⟨high,cap⟩
  · exact case_a join le root adm lab tie
  · exact (case_b join le root adm lab high).mpr cap

end VCSimpler.FO.Unsigned.System.LinearLabels.Copy
