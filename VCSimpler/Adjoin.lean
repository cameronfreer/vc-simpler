module

public import VCSimpler.TerminalTag

/-! # Adjoining one fresh point over a countable directed family -/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Ordinal Set

noncomputable abbrev first := (ω₁ : Ordinal.{0})

/-- A chart height below ω₂, including zero. -/
structure Height where
  ξ : Ordinal.{0}
  lt : ξ < ω_ 2

structure Stage where
  ξ : Ordinal.{0}
  pos : 0 < ξ
  lt : ξ < ω_ 2

@[reducible] def Stage.toHeight (w : Stage) : Height := ⟨w.ξ,w.lt⟩

instance : Coe Stage Height := ⟨Stage.toHeight⟩

open Cardinal in
noncomputable def Height.code (w : Height) (n : ℕ) : Chart (Fin n) w.ξ ↪ Iio first := by
  have lim : #(Iio w.ξ) ≤ ℵ₁ := by
    rw [cardinalMk_Iio,lift_le_aleph_one,← Order.lt_succ_iff, succ_aleph,
        ← card_omega]
    rw [one_add_one_eq_two]
    exact (isInitial_omega 2).card_lt_card.mpr w.lt
  have size : #(Iio first) = ℵ₁ := by simp [first,cardinalMk_Iio]
  have big : (ℵ₀ : Cardinal.{1}) ≤ ℵ₁ := aleph0_lt_aleph_one.le
  apply Classical.choice
  change #(Chart (Fin n) w.ξ) ≤ #(Iio first)
  rw [size]
  apply (mk_le_of_injective (encodeChart w.ξ n).injective).trans
  rw [mk_prod,mk_arrow,mk_option,mk_prod]
  apply mul_le_of_le big
  · exact (lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr inferInstance)).trans big
  simp only [Cardinal.lift_id',mk_fin,Cardinal.lift_natCast,power_natCast]
  apply le_trans _ (power_nat_le (n := n) big)
  apply pow_le_pow_left'
  apply add_le_of_le big _ (one_le_aleph0.trans big)
  exact mul_le_of_le big lim ((lift_le_aleph0.mpr (mk_le_aleph0_iff.mpr inferInstance)).trans big)

noncomputable abbrev Stage.code (w : Stage) (n : ℕ) : Chart (Fin n) w.ξ ↪ Iio first :=
  w.toHeight.code n

variable {w : Height}

structure Node (w : Height) (X : Type*) (K : ℕ∞) where
  n : ℕ
  c : Chart (Fin n) w.ξ
  pt : Fin n ↪ X
  bound : c.topGrade ≤ K

variable {X : Type*} {K : ℕ∞}

theorem bounded_max {i j : ℕ} (hi : ↑i ≤ K) (hj : ↑j ≤ K) : ↑(max i j) ≤ K := by
  rcases max_choice i j with h | h <;> rw [h] <;> assumption

namespace Node

instance : Preorder (Node w X K) where
  le A B := ∃ f : Fin A.n ↪ Fin B.n, A.c.Embeds B.c f ∧ ∀ i, B.pt (f i) = A.pt i
  le_refl A := ⟨Function.Embedding.refl _,⟨by simp,by simp,by simp,fun _ => rfl⟩,fun _ => rfl⟩
  le_trans _ _ _ h k := by
    obtain ⟨f,hf,ef⟩ := h
    obtain ⟨g,hg,eg⟩ := k
    exact ⟨f.trans g,hf.comp hg,fun i => (eg _).trans (ef i)⟩

noncomputable def empty (w : Height) (X : Type*) (K : ℕ∞) : Node w X K where
  n := 0
  c := Generic.uniform w.ξ 0
  pt := ⟨Fin.elim0,Function.injective_of_subsingleton _⟩
  bound := by
    rw [show (Generic.uniform w.ξ 0).topGrade = 0 from
      ((Generic.uniform w.ξ 0).tables.grade_eq_zero_iff.mpr (Subsingleton.elim ..))]
    simp

theorem range_le {A B : Node w X K} (h : A ≤ B) : range A.pt ⊆ range B.pt := by
  obtain ⟨f,_,eq⟩ := h
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,eq i⟩

/-- The labels and relations of the enlarged chart are chosen by the strip.
The map into the carrier always sends the one additional point to x. -/
structure Extra (A : Node w X K) (x : X) where
  c : Chart (Fin (A.n+1)) w.ξ
  emb : A.c.Embeds c (Fin.castAddEmb 1)
  bound : c.topGrade ≤ K
  fresh : x ∉ range A.pt

namespace Extra

variable {A B : Node w X K} {x : X}

def node (E : A.Extra x) : Node w X K where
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
    have grade := s.grade w.ξ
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

structure Good (S : Set (Node w X K)) : Prop where
  count : S.Countable
  dir : DirectedOn (· ≤ ·) S
  nil : Node.empty w X K ∈ S

variable {S : Set (Node w X K)}

/-- A countable directed family has an increasing cofinal sequence above A.
Rebuild the chosen extension along that sequence, keeping its new point fixed. -/
theorem Good.adjoin_controlled (hs : Good S) {A : Node w X K} (ha : A ∈ S) {x : X}
    (fresh : ∀ B ∈ S, x ∉ range B.pt) (E : A.Extra x) :
    ∃ T, Good T ∧ S ⊆ T ∧ E.node ∈ T ∧
      ∀ B ∈ T, B ∈ S ∨ ∃ C ∈ S, ∃ F : C.Extra x, B = F.node := by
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
    .inr ⟨0,rfl⟩,?_⟩
  intro B hB C hC
  obtain ⟨i,hi⟩ := cofinal B hB
  obtain ⟨j,hj⟩ := cofinal C hC
  exact ⟨_,.inr (mem_range_self (max i j)),hi.trans (mono (le_max_left ..)),hj.trans (mono (le_max_right ..))⟩
  rintro D (old | ⟨i,rfl⟩)
  · exact .inl old
  exact .inr ⟨_,(p i).1.property,(p i).2,rfl⟩

theorem Good.adjoin (hs : Good S) {A : Node w X K} (ha : A ∈ S) {x : X}
    (fresh : ∀ B ∈ S, x ∉ range B.pt) (E : A.Extra x) :
    ∃ T, Good T ∧ S ⊆ T ∧ E.node ∈ T := by
  obtain ⟨T,ht,st,mem,_⟩ := hs.adjoin_controlled ha fresh E
  exact ⟨T,ht,st,mem⟩

end VCSimpler.UncountableModel
