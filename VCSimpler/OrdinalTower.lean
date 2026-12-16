module

public import VCSimpler.ExtremeChain
public import VCSimpler.RequestSchedule

/-! # Building a complete family one point at a time

At each ordinal we can either meet an extension request or prescribe the
singleton color of the new point. Each marker departs at round zero, so
its final grade is zero even when its initial color is large.
-/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Chart Set Coding

abbrev Task (w : Height) (X : Type) (K : ℕ∞) :=
  Index ⊕ (Σ A : Node w X K, Chart (Fin (A.n + 1)) w.ξ)

section

variable {w : Height} {X : Type} {K : ℕ∞}

/-- All newly inserted charts are one-point extensions of old charts. -/
structure Step (x : X) (S T : Set (Node w X K)) : Prop where
  good : Good T
  inc : S ⊆ T
  cover : ∃ B ∈ T, x ∈ range B.pt
  form : ∀ B ∈ T, B ∈ S ∨ ∃ A ∈ S, ∃ E : A.Extra x, B = E.node

variable {x : X} {S : Set (Node w X K)}

theorem add (hs : Good S) (fresh : ∀ B ∈ S, x ∉ range B.pt)
    {A} (ha : A ∈ S) (E : A.Extra x) : ∃ T, Step x S T ∧ E.node ∈ T := by
  obtain ⟨T,ht,inc,he,form⟩ := hs.adjoin_controlled ha fresh E
  exact ⟨T,⟨ht,inc,⟨_,he,E.last⟩,form⟩,he⟩

end

section

variable {w : Stage} {X : Type} {K : ℕ∞}

noncomputable def marker (w : Stage) (K : ℕ∞) (x : X) (d : ℕ+) : Node w X K where
  n := 1
  c := Uniform.departing (Fin 1) d w.pos
  pt := ⟨fun _ => x, Function.injective_of_subsingleton _⟩
  bound := by
    have h : (Uniform.departing (Fin 1) d w.pos).topGrade = 0 :=
      (Uniform.tables (Fin 1) d).grade_eq_zero_iff.mpr (by
        ext; simp [Uniform.departing, finalTop])
    simp [h]

def Answer (color : Index → ℕ+) (x : X) (S T : Set (Node w X K)) : Task w X K → Prop
  | .inl i => marker w K x (color i) ∈ T
  | .inr ⟨A,D⟩ => A ∈ S → A.c.Embeds D (Fin.castAddEmb 1) → D.topGrade ≤ K →
      ∃ B ∈ T, Accepts A D B

variable {x : X} {S : Set (Node w X K)}

theorem add_marker (hs : Good S) (fresh : ∀ B ∈ S, x ∉ range B.pt) (d : ℕ+) :
    ∃ T, Step x S T ∧ marker w K x d ∈ T := by
  let E : (Node.empty w X K).Extra x :=
    ⟨Uniform.departing (Fin 1) d w.pos, Generic.empty_embeds _ _,
      (marker w K x d).bound, fresh _ hs.nil⟩
  have eq : E.node = marker w K x d := by
    have he : E.node.pt = (marker w K x d).pt := by
      apply Function.Embedding.ext
      intro i
      obtain ⟨j,hj⟩ := E.last
      have : i = j := Subsingleton.elim (α := Fin 1) i j
      exact this.symm ▸ hj
    exact congrArg (fun p => Node.mk 1 (Uniform.departing (Fin 1) d w.pos) p
      (marker w K x d).bound) he
  exact eq ▸ add hs fresh hs.nil E

private theorem run_task (hs : Good S) (fresh : ∀ B ∈ S, x ∉ range B.pt)
    (color : Index → ℕ+) (r : Task w X K) :
    ∃ T, Step x S T ∧ Answer color x S T r := by
  rcases r with i | ⟨A,D⟩
  · exact add_marker hs fresh (color i)
  by_cases ok : A ∈ S ∧ A.c.Embeds D (Fin.castAddEmb 1) ∧ D.topGrade ≤ K
  · let E : A.Extra x := ⟨D,ok.2.1,ok.2.2,fresh _ ok.1⟩
    obtain ⟨T,step,he⟩ := add hs fresh ok.1 E
    refine ⟨T,step,fun _ _ _ => ⟨_,he,Function.Embedding.refl _,?_,?_⟩⟩
    · change D.Embeds D (Function.Embedding.refl _)
      exact ⟨by simp,by simp,by simp,fun _ => rfl⟩
    exact fun i => Fin.append_left A.pt (fun _ : Fin 1 => x) i
  obtain ⟨T,step,_⟩ := add_marker hs fresh 1
  exact ⟨T,step,fun a b c => (ok ⟨a,b,c⟩).elim⟩

end

section

variable {w : Height} {X : Type} {K : ℕ∞}

/-- The history records how points were inserted. It is not a predicate
of the resulting structure. -/
structure History (w : Height) (e : Index ≃ X) (K : ℕ∞) where
  stage : Index → Set (Node w X K)
  mono : Monotone stage
  step (i) : Step (e i) (prior i (fun j _ => stage j)) (stage i)
  bound (i) : ∀ B ∈ stage i, ∀ j, e j ∈ range B.pt → j ≤ i

variable {e : Index ≃ X}

/-- Any condition on a single step that can be met over every countable
prior family can be enforced throughout a history. -/
theorem build_steps (e : Index ≃ X)
    (rule : Index → Set (Node w X K) → Set (Node w X K) → Prop)
    (run : ∀ i S, Good S → (∀ B ∈ S, e i ∉ range B.pt) → ∃ T, Step (e i) S T ∧ rule i S T) :
    ∃ H : History w e K, ∀ i, rule i (prior i (fun j _ => H.stage j)) (H.stage i) := by
  classical
  have next (i : Index) (S : Set (Node w X K)) :
      ∃ T, S ⊆ T ∧ (Good S → Good T) ∧
        (Good S → (∀ B ∈ S, e i ∉ range B.pt) →
          Step (e i) S T ∧ rule i S T) := by
    by_cases ok : Good S ∧ ∀ B ∈ S, e i ∉ range B.pt
    · obtain ⟨T,s,a⟩ := run i S ok.1 ok.2
      exact ⟨T,s.inc,fun _ => s.good,fun _ _ => ⟨s,a⟩⟩
    exact ⟨S,Subset.rfl,id,fun h f => (ok ⟨h,f⟩).elim⟩
  let F : Index → Set (Node w X K) :=
    wellFounded_lt.fix (fun i p => (next i (prior i p)).choose)
  let P (i : Index) := prior i (fun j _ => F j)
  have eq (i) : F i = (next i (P i)).choose := WellFounded.fix_eq ..
  have mono : Monotone F := by
    intro i j le
    rcases le.eq_or_lt with rfl | lt
    · exact Subset.rfl
    rw [eq j]
    exact fun _ h => (next j (P j)).choose_spec.1 (.inr (mem_iUnion.mpr ⟨⟨i,lt⟩,h⟩))
  have good (i) : Good (P i) := by
    apply good_prior mono _ i
    intro j h
    rw [eq j]
    exact (next j (P j)).choose_spec.2.1 h
  have run (i) : (∀ B ∈ F i, ∀ j, e j ∈ range B.pt → j ≤ i) ∧
      Step (e i) (P i) (F i) ∧ rule i (P i) (F i) := by
    induction i using (wellFounded_lt (α := Index)).induction with
    | h i ih =>
      have old : ∀ B ∈ P i, ∀ j, e j ∈ range B.pt → j < i := by
        rintro B (rfl | h) j mem
        · obtain ⟨k,_⟩ := mem
          exact Fin.elim0 k
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        exact lt_of_le_of_lt ((ih k.val k.property).1 _ hk j mem) k.property
      have fresh : ∀ B ∈ P i, e i ∉ range B.pt :=
        fun B h m => (lt_irrefl i) (old B h i m)
      rw [eq i]
      have b := (next i (P i)).choose_spec.2.2 (good i) fresh
      refine ⟨?_,b⟩
      intro B h j m
      rcases b.1.form B h with prev | ⟨A,ha,E,rfl⟩
      · exact (old B prev j m).le
      exact (E.old_or_last m).elim (fun n => (old A ha j n).le) (fun n => (e.injective n).le)
  exact ⟨⟨F,mono,fun i => (run i).2.1,fun i => (run i).1⟩,fun i => (run i).2.2⟩

def History.family (H : History w e K) := ⋃ i, H.stage i

end

variable {w : Stage} {X : Type} {K : ℕ∞} {e : Index ≃ X}

/-- Meet the prescribed tasks without adding any points out of order. -/
theorem build (e : Index ≃ X) (color : Index → ℕ+) (task : Index → Task w X K) :
    ∃ H : History w e K, ∀ i,
      Answer color (e i) (prior i (fun j _ => H.stage j)) (H.stage i) (task i) := by
  exact build_steps e (fun i S T => Answer color (e i) S T (task i))
    fun i _ g fresh => run_task g fresh color (task i)

namespace History

variable (H : History w e K)

theorem complete {task : Index → Task w X K}
    (often : ∀ r (i : Index), ∃ j, i < j ∧ task j = r)
    {color} (ans : ∀ i, Answer color (e i) (prior i (fun j _ => H.stage j)) (H.stage i)
      (task i)) : Complete H.family := by
  refine ⟨directedOn_iUnion H.mono.directed_le (fun i => (H.step i).good.dir),
    mem_iUnion.mpr ⟨⟨0,Ordinal.omega_pos 1⟩,(H.step _).good.nil⟩,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨B,hb,hx⟩ := (H.step i).cover
    exact ⟨B,mem_iUnion.mpr ⟨i,hb⟩,hx⟩
  · intro A ha D emb _ le
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,lt,hj⟩ := often (.inr ⟨A,D⟩) i
    have a := ans j
    rw [hj, Answer] at a
    obtain ⟨B,hb,ok⟩ := a (.inr (mem_iUnion.mpr ⟨⟨i,lt⟩,hi⟩)) emb le
    exact ⟨B,mem_iUnion.mpr ⟨j,hb⟩,ok⟩

end History
end VCSimpler.UncountableModel.Tower
