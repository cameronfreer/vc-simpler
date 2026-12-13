module

public import VCSimpler.TerminalTag

/-! # Adjoining one fresh point over a countable directed family -/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Ordinal Set

noncomputable abbrev first := (ω₁ : Ordinal.{0})

structure Node (X : Type*) (K : ℕ∞) where
  n : ℕ
  c : Chart (Fin n) first
  pt : Fin n ↪ X
  bound : c.topGrade ≤ K

variable {X : Type*} {K : ℕ∞}

theorem bounded_max {i j : ℕ} (hi : ↑i ≤ K) (hj : ↑j ≤ K) : ↑(max i j) ≤ K := by
  rcases max_choice i j with h | h <;> rw [h] <;> assumption

namespace Node

instance : Preorder (Node X K) where
  le A B := ∃ f : Fin A.n ↪ Fin B.n, A.c.Embeds B.c f ∧ ∀ i, B.pt (f i) = A.pt i
  le_refl A := ⟨Function.Embedding.refl _,⟨by simp,by simp,by simp,fun _ => rfl⟩,fun _ => rfl⟩
  le_trans _ _ _ h k := by
    obtain ⟨f,hf,ef⟩ := h
    obtain ⟨g,hg,eg⟩ := k
    exact ⟨f.trans g,hf.comp hg,fun i => (eg _).trans (ef i)⟩

noncomputable def empty (X : Type*) (K : ℕ∞) : Node X K where
  n := 0
  c := Generic.uniform first 0
  pt := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  bound := by
    rw [show (Generic.uniform first 0).topGrade = 0 from
      ((Generic.uniform first 0).tables.grade_eq_zero_iff.mpr (Subsingleton.elim ..))]
    simp

theorem range_le {A B : Node X K} (h : A ≤ B) : range A.pt ⊆ range B.pt := by
  obtain ⟨f,_,eq⟩ := h
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,eq i⟩

/-- The labels and relations of the enlarged chart are chosen by the strip.
The map into the carrier always sends the one additional point to x. -/
structure Extra (A : Node X K) (x : X) where
  c : Chart (Fin (A.n+1)) first
  emb : A.c.Embeds c (Fin.castAddEmb 1)
  bound : c.topGrade ≤ K
  fresh : x ∉ range A.pt

namespace Extra

variable {A B : Node X K} {x : X}

def node (E : A.Extra x) : Node X K where
  n := A.n+1
  c := E.c
  pt := ⟨Fin.append A.pt (fun _ : Fin 1 => x), Fin.append_injective_iff.mpr
    ⟨A.pt.injective,Function.injective_of_subsingleton _,fun i _ h => E.fresh ⟨i,h⟩⟩⟩
  bound := E.bound

theorem contains (E : A.Extra x) : A ≤ E.node :=
  ⟨_,E.emb,fun i => Fin.append_left A.pt (fun _ : Fin 1 => x) i⟩

theorem last (E : A.Extra x) : x ∈ range E.node.pt :=
  ⟨Fin.natAdd A.n 0, Fin.append_right A.pt (fun _ : Fin 1 => x) 0⟩

theorem grow (E : A.Extra x) (h : A ≤ B) (fresh : x ∉ range B.pt) :
    ∃ F : B.Extra x, E.node ≤ F.node := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨G,s⟩ := strip hf E.emb False
  have le : G.topGrade ≤ K := by
    have grade := s.grade first
    simp only [atGrade_self] at grade
    rw [grade]
    exact bounded_max B.bound E.bound
  refine ⟨⟨G,s.left,le,fresh⟩,_,s.right,?_⟩
  intro i
  change Fin.append B.pt (fun _ : Fin 1 => x) (donorInclusion f 1 i) =
    Fin.append A.pt (fun _ : Fin 1 => x) i
  induction i using Fin.addCases with
  | left i => rw [donor_left,Fin.append_left,Fin.append_left,ef]
  | right i => rw [donor_right,Fin.append_right,Fin.append_right]

end Extra
end Node

structure Good (S : Set (Node X K)) : Prop where
  count : S.Countable
  dir : DirectedOn (· ≤ ·) S
  nil : Node.empty X K ∈ S

variable {S : Set (Node X K)}

/-- A countable directed family has an increasing cofinal sequence above A.
Rebuild the chosen extension along that sequence, keeping its new point fixed. -/
theorem Good.adjoin (hs : Good S) {A : Node X K} (ha : A ∈ S) {x : X}
    (fresh : ∀ B ∈ S, x ∉ range B.pt) (E : A.Extra x) :
    ∃ T, Good T ∧ S ⊆ T ∧ E.node ∈ T := by
  classical
  let : Countable S := hs.count
  let : Nonempty S := ⟨⟨A,ha⟩⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat S
  let State := Σ B : S, B.val.Extra x
  have next (n : ℕ) (P : State) :
      ∃ Q : State, (enum n).val ≤ Q.1.val ∧ P.2.node ≤ Q.2.node := by
    obtain ⟨B,hb,l,r⟩ := hs.dir _ P.1.property _ (enum n).property
    obtain ⟨F,le⟩ := P.2.grow l (fresh B hb)
    exact ⟨⟨⟨B,hb⟩,F⟩,r,le⟩
  let p (n : ℕ) : State := Nat.rec ⟨⟨A,ha⟩,E⟩ (fun i P => (next i P).choose) n
  let b (n : ℕ) := (p n).2.node
  have mono : Monotone b := monotone_nat_of_le_succ fun i => (next i (p i)).choose_spec.2
  have cofinal : ∀ B ∈ S ∪ range b, ∃ i, B ≤ b i := by
    rintro B (h | ⟨i,rfl⟩)
    · obtain ⟨n,eq⟩ := onto ⟨B,h⟩
      have le : (enum n).val ≤ (p (n+1)).1.val := (next n (p n)).choose_spec.1
      rw [eq] at le
      exact ⟨n+1,le.trans (p (n+1)).2.contains⟩
    · exact ⟨i,le_rfl⟩
  refine ⟨S ∪ range b,⟨hs.count.union (countable_range b),?_,.inl hs.nil⟩,subset_union_left,
    .inr ⟨0,rfl⟩⟩
  intro B hB C hC
  obtain ⟨i,hi⟩ := cofinal B hB
  obtain ⟨j,hj⟩ := cofinal C hC
  exact ⟨_,.inr (mem_range_self (max i j)),hi.trans (mono (le_max_left ..)),hj.trans (mono (le_max_right ..))⟩

end VCSimpler.UncountableModel
