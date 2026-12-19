module

public import VCSimpler.FO.FacePool

/-! # Supported patterns for simultaneous factorial representations

Use common point coordinates (support and index within that support).
The type of transversals can be infinite. Only the local pattern keys
and the set of prefixes need to be finite.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset
open scoped Classical
noncomputable section

variable {I X T K : Type*} [DecidableEq I] [DecidableEq X]

/-- A point is on the boundary of a part when its support is smaller
than the union of the supports of the part. -/
def boundaryOf (u : X → Finset I) (A : Finset X) :=
  A.filter fun x => u x ≠ A.biUnion u

/-- The support filter is precisely the trace on the union of the
strictly smaller faces, as in the parent formula of §3. -/
theorem boundaryOf_eq (u : X → Finset I) {A F : Finset X} (sub : A ⊆ F) :
    boundaryOf u A = A ∩ (A.biUnion u).ssubsets.biUnion
      (fun t => F.filter fun x => u x ⊆ t) := by
  ext x
  rw [boundaryOf, mem_filter, mem_inter, mem_biUnion]
  refine and_congr_right fun hx => ?_
  constructor
  · intro ne
    have lt := Finset.ssubset_iff_subset_ne.mpr ⟨subset_biUnion_of_mem u hx, ne⟩
    exact ⟨u x, mem_ssubsets.mpr lt, mem_filter.mpr ⟨sub hx, Subset.refl _⟩⟩
  · rintro ⟨t, ht, h⟩ e
    exact (mem_ssubsets.mp ht).2 (e ▸ (mem_filter.mp h).2 : A.biUnion u ⊆ t)

/-- Supply the parent field using the geometric boundary trace and
containment in one smaller face. -/
theorem parent_of_trace (u : X → Finset I) {A F : Finset X} {parts : Finset (Finset X)}
    (sub : A ⊆ F)
    (h : let D := A ∩ (A.biUnion u).ssubsets.biUnion (fun t => F.filter fun x => u x ⊆ t)
         D ∈ parts ∧ ∃ t ⊂ A.biUnion u, D ⊆ F.filter fun x => u x ⊆ t) :
    boundaryOf u A ∈ parts ∧ (boundaryOf u A).biUnion u ⊂ A.biUnion u := by
  rw [boundaryOf_eq u sub]
  obtain ⟨part, t, lt, le⟩ := h
  exact ⟨part, Finset.ssubset_of_subset_of_ssubset
    (biUnion_subset.mpr fun _ hx => (mem_filter.mp (le hx)).2) lt⟩

/-- A pattern restricts to a key on each support. Subblock membership
in that support depends only on its key. The parent condition refers
only to the actual finite subblocks in one transversal. -/
structure Patterns (I X T K : Type*) [DecidableEq I] [DecidableEq X] where
  pts : T → Finset X
  parts : T → Finset (Finset X)
  supp : X → Finset I
  key : T → Finset I → K
  size : Finset I → ℕ
  zero : size ∅ = 0
  mono : ∀ {s t}, s ⊂ t → size s < size t
  inside : ∀ {p A}, A ∈ parts p → A ⊆ pts p
  single : ∀ {p x}, x ∈ pts p → {x} ∈ parts p
  inter : ∀ {p A B}, A ∈ parts p → B ∈ parts p → A ∩ B ∈ parts p
  faces : ∀ p s, (pts p).filter (fun x => supp x ⊆ s) ∈ parts p
  padded : ∀ p s, ((pts p).filter (fun x => supp x ⊆ s)).card = size s
  restrict : ∀ {p q s t}, key p s = key q s → t ⊆ s → key p t = key q t
  localPart : ∀ {p q A}, key p (A.biUnion supp) = key q (A.biUnion supp) →
    A ∈ parts p → A ∈ parts q
  parent : ∀ {p A}, A ∈ parts p → A.card < size (A.biUnion supp) →
    boundaryOf supp A ∈ parts p ∧ (boundaryOf supp A).biUnion supp ⊂ A.biUnion supp

namespace Patterns

variable (P : Patterns I X T K) {p q : T} {s : Finset I} {A B : Finset X}

def face (p : T) (s : Finset I) := (P.pts p).filter fun x => P.supp x ⊆ s

def span (A : Finset X) := A.biUnion P.supp

@[simp] theorem span_single (x : X) : P.span {x} = P.supp x := by simp [span]

theorem face_iff (ha : A ∈ P.parts p) : A ⊆ P.face p s ↔ P.span A ⊆ s := by
  rw [span, biUnion_subset]
  exact ⟨fun h _ hx => (mem_filter.mp (h hx)).2,
    fun h _ hx => mem_filter.mpr ⟨P.inside ha hx, h _ hx⟩⟩

theorem inside_face (ha : A ∈ P.parts p) : A ⊆ P.face p (P.span A) :=
  (P.face_iff ha).mpr (Subset.refl _)

theorem span_face (p : T) (s : Finset I) : P.span (P.face p s) = s := by
  have a : P.face p s ∈ P.parts p := P.faces p s
  have le := (P.face_iff (s := s) a).mp (Subset.refl _)
  by_contra ne
  have lt := P.mono (Finset.ssubset_iff_subset_ne.mpr ⟨le, ne⟩)
  have h := card_le_card (P.inside_face a)
  rw [← P.padded p, ← P.padded p s] at lt
  exact lt.not_ge h

/-- The local membership hypothesis already identifies the actual faces
in the shared coordinates. -/
theorem face_eq (h : P.key p s = P.key q s) : P.face p s = P.face q s := by
  have sub (a b : T) (e : P.key a s = P.key b s) : P.face a s ⊆ P.face b s := by
    have key : P.key a (P.span (P.face a s)) = P.key b (P.span (P.face a s)) := by
      rw [P.span_face, e]
    have mem : P.face a s ∈ P.parts b := P.localPart key (P.faces a s)
    exact (P.face_iff mem).mpr (P.span_face a s).le
  exact Subset.antisymm (sub p q h) (sub q p h.symm)

/-- A case contains no reference to a choice outside the support. -/
def Valid (v : K × Finset X) : Prop :=
  (∃ p, P.key p (P.span v.2) = v.1 ∧ v.2 ∈ P.parts p) ∧
    v.2.card < P.size (P.span v.2)

abbrev Case := {v : K × Finset X // P.Valid v}

def rep (c : P.Case) : T := c.property.1.choose

theorem key_rep (c : P.Case) : P.key (P.rep c) (P.span c.val.2) = c.val.1 :=
  c.property.1.choose_spec.1

theorem mem_rep (c : P.Case) : c.val.2 ∈ P.parts (P.rep c) :=
  c.property.1.choose_spec.2

theorem mem_of_key (c : P.Case) (e : P.key p (P.span c.val.2) = c.val.1) :
    c.val.2 ∈ P.parts p :=
  P.localPart ((P.key_rep c).trans e.symm) (P.mem_rep c)

/-- A common face receives a left index. A proper spanning part receives
its restricted key paired with its point set. -/
def code (p : T) (A : Finset X) : Index I P.Case :=
  if h : P.Valid (P.key p (P.span A), A) then .inr ⟨_, h⟩ else .inl (P.span A)

theorem code_eq (h : P.key p (P.span A) = P.key q (P.span A)) :
    P.code p A = P.code q A := by
  unfold code
  rw [h]

theorem code_right {c : P.Case} :
    P.code p A = .inr c ↔ A = c.val.2 ∧ P.key p (P.span A) = c.val.1 := by
  unfold code
  split
  · rename_i h
    rw [Sum.inr.injEq, Subtype.ext_iff, Prod.mk.injEq]
    exact and_comm
  · rename_i h
    refine iff_of_false (by simp) ?_
    rintro ⟨rfl, e⟩
    exact h (by rw [e]; exact c.property)

theorem code_left (ha : A ∈ P.parts p) :
    P.code p A = .inl s ↔ A = P.face p s := by
  constructor
  · unfold code
    split
    · simp
    rename_i no
    intro e
    cases Sum.inl.inj e
    refine eq_of_subset_of_card_le (P.inside_face ha) ?_
    rw [face, P.padded]
    exact le_of_not_gt fun lt => no ⟨⟨p, rfl, ha⟩, lt⟩
  · rintro rfl
    unfold code
    rw [P.span_face, dite_eq_right]
    intro h
    exact h.2.ne (by change (P.face p s).card = P.size (P.span (P.face p s))
                     rw [P.span_face]; exact P.padded p s)

def parentCode (c : P.Case) := P.code (P.rep c) (boundaryOf P.supp c.val.2)

theorem code_parent {c : P.Case} (e : P.code p A = .inr c) :
    P.code p (boundaryOf P.supp A) = P.parentCode c := by
  obtain ⟨rfl, key⟩ := P.code_right.mp e
  exact P.code_eq (P.restrict (key.trans (P.key_rep c).symm)
    (P.parent (P.mem_rep c) c.property.2).2.1)

theorem code_span (p : T) (A : Finset X) :
    Sum.elim id (fun c : P.Case => P.span c.val.2) (P.code p A) = P.span A := by
  unfold code
  split <;> rfl

theorem code_size (ha : A ∈ P.parts p) :
    Sum.elim P.size (fun c : P.Case => c.val.2.card) (P.code p A) = A.card := by
  cases h : P.code p A with
  | inl s => rw [(P.code_left ha).mp h]; exact (P.padded p s).symm
  | inr c => rw [(P.code_right.mp h).1]; rfl

/-- One representative per support and key suffices to bound the set of
cases, even without finiteness of the point type or the transversals. -/
theorem finite_cases [Fintype I] [Finite K] : Finite P.Case := by
  by_cases h : Nonempty T
  · let _ := Fintype.ofFinite K
    let pick (a : Finset I × K) := Classical.epsilon fun p => P.key p a.1 = a.2
    let idx (c : P.Case) := (P.span c.val.2, c.val.1)
    have mem (c : P.Case) : c.val.2 ∈ P.parts (pick (idx c)) :=
      P.mem_of_key c (Classical.epsilon_spec (p := fun p => P.key p (P.span c.val.2) = c.val.1)
        ⟨P.rep c, P.key_rep c⟩)
    let f : P.Case → Σ a : Finset I × K, ↥(P.parts (pick a)) :=
      fun c => ⟨idx c, c.val.2, mem c⟩
    refine Finite.of_injective f ?_
    intro c d e
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.fst.2) e)
      (congrArg (fun z => z.snd.val) e))
  · let _ : IsEmpty P.Case := ⟨fun c => h ⟨P.rep c⟩⟩
    infer_instance

instance casesFintype [Fintype I] [Finite K] : Fintype P.Case :=
  letI := P.finite_cases
  Fintype.ofFinite _

end Patterns
end
end VCSimpler.FO.FacePool
