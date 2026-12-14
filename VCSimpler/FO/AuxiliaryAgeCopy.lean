module

public import VCSimpler.FO.AuxiliaryAgeSplit

/-! # Copying a tuple and its implicit centers after changing the marks -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.AgeProof

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TriangleGraph TriangleGraph.CutLift
open scoped TriangleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

def Anchored (G : SimpleGraph V) (x : V) (z : Center G) : Prop :=
  z.val = x ∨ G.Adj z.val x

theorem anchor_unique (l : TriangleGraph.Laws G) {x : V} {a b : Center G}
    (h : Anchored G x a) (k : Anchored G x b) : a = b := by
  apply Subtype.ext
  rcases h with rfl | h <;> rcases k with e | k
  · exact e.symm
  · exact (owners_nonadjacent l b.property a.property k).elim
  · exact (owners_nonadjacent l a.property b.property (e.symm ▸ h)).elim
  · exact owner_unique l b.property a.property k h

theorem anchor_exists (l : TriangleGraph.Laws G) (x : V) : ∃ a, Anchored G x a := by
  by_cases h : Owner G x
  · exact ⟨⟨x,h⟩,.inl rfl⟩
  obtain ⟨o,_,ho,t⟩ := (tip_iff l x).mpr h
  exact ⟨⟨o,ho⟩,.inr t.1⟩

theorem recopy {P Q : Tests (Center G)} {u : Center G → W}
    (A : Presents G Subtype.val P) (B : Presents H u Q)
    (a : Fin n ↪ V) (o : Fin n → Center G) (ho : ∀ i, Anchored G (a i) (o i))
    (agree : ∀ k c, (∀ i, c i ∈ Set.range o) → (P k c ↔ Q k c)) :
    ∃ b : Fin n ↪ W, (∀ i j, H.Adj (b i) (b j) ↔ G.Adj (a i) (a j)) ∧
      ∀ i, Anchored H (b i) (B.center (o i)) := by
  classical
  let R : Center G → Center H → Prop := fun x y => x ∈ Set.range o ∧ B.center x = y
  have he : TriangleGraph.CutLift.Compatible (onCenters Subtype.val P) (onCenters u Q) R := by
    refine ⟨fun _ _ _ _ h k => by rw [← h.2,← k.2,B.center.injective.eq_iff],?_⟩
    intro k c d h
    have eq : Subtype.val ∘ d = u ∘ c := funext fun i => congrArg Subtype.val (h i).2.symm
    rw [eq,onCenters_iff Subtype.val_injective,onCenters_iff B.inj]
    exact agree k c fun i => (h i).1
  have cover (s : Finset (Fin n)) : ∃ p : Tips R, ∀ i ∈ s, ∃ y, p.combined (a i) y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Tips.empty _,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨p,hp⟩ := ih
      have r : R (o i) (B.center (o i)) := ⟨Set.mem_range_self i,rfl⟩
      rcases ho i with e | adj
      · refine ⟨p,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact ⟨_,.inl ⟨_,_,r,e,rfl⟩⟩
        · exact hp j h
      obtain ⟨_,tri⟩ := A.laws.incident (o i).property adj
      obtain ⟨q,⟨_,hq⟩,le⟩ := p.add A.laws B.laws A.sound B.ext he r tri
      refine ⟨q,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact ⟨_,.inr hq⟩
      obtain ⟨y,hy⟩ := hp j h
      exact ⟨y,hy.imp_right (le _ _)⟩
  obtain ⟨p,hp⟩ := cover Finset.univ
  choose b hb using fun i => hp i (Finset.mem_univ _)
  have atPair := fun i j => p.atomic A.laws B.laws he (hb i) (hb j)
  refine ⟨⟨b,fun i j h => a.injective ((atPair i j).1.mpr h)⟩,
    fun i j => (atPair i j).2.symm,?_⟩
  intro i
  have c : p.combined (o i).val (B.center (o i)).val :=
    .inl ⟨_,_,⟨Set.mem_range_self i,rfl⟩,rfl,rfl⟩
  have t := p.atomic A.laws B.laws he c (hb i)
  exact (or_congr t.1 t.2).mp (ho i)

theorem reports_agree {M : Type} [lang.Structure M] {C : ℕ → M → Prop}
    {F : Set M} (p : Remarking.Preserves n F C) (k : ℕ) (c : Fin k → M) (h : ∀ i, c i ∈ F) :
    reports lang M k c ↔ (letI := Construction.Paint.model C; reports lang M k c) := by
  have step (r : TestIndices.Atom lang) (e : r.size = k) :=
    unchanged p r.symbol (r.pattern.expand (c ∘ Fin.castLE (r.arity_le_size.trans_eq e)))
      (fun _ => h _)
  exact ⟨fun z r e => (step r e).symm.trans (z r e),fun z r e => (step r e).trans (z r e)⟩

end VCSimpler.FO.Auxiliary.AgeProof
