module

public import VCSimpler.ForestIso
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The underlying simple graph is a forest

A point outside a closed set has at most one neighbor in it, by the
three-point lemma. A minimal cover then exposes a leaf in any finite set.
-/

@[expose] public section

namespace VCSimpler

theorem Tables.leaf {α : Type} [Fintype α] [DecidableEq α] (p : Tables α)
    (S : Finset α) (ne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k →
      p.closed {i,j} → p.closed {i,k} → j = k := by
  suffices aux : ∀ U, p.closed U → S ⊆ U →
      ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k →
        p.closed {i,j} → p.closed {i,k} → j = k from
    aux _ p.univ_closed (Finset.subset_univ _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro cl sub
    rcases lt_or_ge 1 U.card with big | small
    · obtain ⟨C,_,cu,_,cc,_,_,sz,_⟩ := p.binary cl big
      by_cases h : S ⊆ C
      · exact ih C ⟨cu,fun t => by have := Finset.card_le_card t; omega⟩ cc h
      obtain ⟨i,hi,out⟩ := Finset.not_subset.mp h
      have eq : insert i C = U := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (sub hi) cu) (by rw [Finset.card_insert_of_notMem out,sz])
      refine ⟨i,hi,?_⟩
      intro j hj k hk ij ik a b
      have jc : j ∈ C := (Finset.mem_insert.mp (eq.symm ▸ sub hj)).resolve_left (Ne.symm ij)
      have kc : k ∈ C := (Finset.mem_insert.mp (eq.symm ▸ sub hk)).resolve_left (Ne.symm ik)
      have t := p.three a cc b (Finset.mem_insert_self ..) (by simp : j ∈ ({i,j} : Finset α))
        jc kc (by simp : k ∈ ({i,k} : Finset α)) (Finset.mem_insert_self ..)
      simp [out,Ne.symm ik,Ne.symm ij] at t
      exact t.elim Eq.symm id
    · obtain ⟨i,hi⟩ := ne
      exact ⟨i,hi,fun j hj k hk _ _ _ _ => Finset.card_le_one.mp small _ (sub hj) _ (sub hk)⟩

namespace Reading

open Chart Context Coding SimpleGraph

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

def underlying (M : Type*) [chartLanguage.Structure M] : SimpleGraph M where
  Adj x y := x ≠ y ∧ (Edge x y ∨ Edge y x)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,Or.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem pair_closed (r : Receiver ξ l) (C : Context ξ l) {i j}
    (a : Edge (C.point i) (C.point j)) : C.chart.tables.closed {i,j} := by
  have pair {i j} {P : BaseChart 2} (h : Names P ![C.point i,C.point j]) :
      C.chart.tables.closed {i,j} := by
    let D : Context ξ l := ⟨_,r.1.namedChart P _ h,_,h,fun _ => rfl⟩
    have t := inter_closed r.1 C D
    have eq : indices C.point (Set.range D.point) = {i,j} := by
      ext k
      rw [mem_indices,Set.mem_range]
      constructor
      · rintro ⟨u,e⟩
        have e' := e
        fin_cases u
        · exact Finset.mem_insert.mpr (.inl ((C.injective r.1 e').symm))
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr ((C.injective r.1 e').symm)))
      · intro hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    rwa [eq] at t
  rcases a with ⟨_,_,_,_,h,_⟩ | ⟨_,_,_,_,h,_⟩ | ⟨_,_,_,_,h,_⟩
  · rw [Finset.pair_comm]; exact pair h
  · exact pair h
  · rw [Finset.pair_comm]; exact pair h

theorem finite_leaf (r : Receiver ξ l) (S : Finset M) (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (underlying M).Adj x y → (underlying M).Adj x z → y = z := by
  classical
  obtain ⟨C,sub⟩ := exists_cover r.1 (fun x : S => x.val)
  have cover (x) (hx : x ∈ S) : ∃ i, C.point i = x := sub ⟨⟨x,hx⟩,rfl⟩
  have lift : (indices C.point S).Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,rfl⟩ := cover x hx
    exact ⟨i,mem_indices.mpr hx⟩
  have cl {i j} (h : (underlying M).Adj (C.point i) (C.point j)) :
      C.chart.tables.closed {i,j} := by
    rcases h.2 with a | a
    · exact pair_closed r C a
    · rw [Finset.pair_comm]; exact pair_closed r C a
  obtain ⟨i,hi,u⟩ := C.chart.tables.leaf _ lift
  refine ⟨C.point i,mem_indices.mp hi,?_⟩
  intro y hy z hz
  obtain ⟨j,rfl⟩ := cover y hy
  obtain ⟨k,rfl⟩ := cover z hz
  intro a b
  exact congrArg C.point (u _ (mem_indices.mpr hy) _ (mem_indices.mpr hz)
    (fun e => a.ne (congrArg C.point e)) (fun e => b.ne (congrArg C.point e)) (cl a) (cl b))

theorem forest_acyclic (r : Receiver ξ l) : (underlying M).IsAcyclic := by
  classical
  intro v p hp
  obtain ⟨x,hx,h⟩ := finite_leaf r p.support.toFinset
    ⟨v,List.mem_toFinset.mpr p.start_mem_support⟩
  let q := p.rotate x (List.mem_toFinset.mp hx)
  have hc : q.IsCycle := hp.rotate _
  have inside (i : ℕ) : q.getVert i ∈ p.support.toFinset :=
    List.mem_toFinset.mpr ((p.mem_support_rotate_iff x _).mp (q.getVert_mem_support i))
  exact hc.snd_ne_penultimate
    (h _ (inside 1) _ (inside _) (q.adj_snd hc.not_nil) (q.adj_penultimate hc.not_nil).symm)

end Reading
end VCSimpler
