module

public import VCSimpler.FO.TriangleComputeData
import Mathlib.Data.Fintype.Card

/-! # Checking a finite list of tip edges on its initial segment -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

variable {o : ℕ → ℕ} {P : List ℕ → Prop} {n : ℕ} {E : Edges} {S : SimpleGraph Dot}

/-- A valid extension certifies every bounded check, even if the list has later edges. -/
theorem safe_of_agree (rich : Rich o) (eq : Agree (tips E) S n)
    (v : Valid o (onCenters Sum.inl (allowed P)) S) : Safe o P n E := by
  refine ⟨fun a b ha hb same e => v.1.same a b same ((eq a b ha hb).mp e), ?_, ?_⟩
  · rintro a b c ha hb hc ⟨ab, ac, bc⟩
    exact v.1.free a b c ⟨(eq a b ha hb).mp ab, (eq a c ha hc).mp ac, (eq b c hb hc).mp bc⟩
  · intro k hk _ a early inj links
    let c : Fin k → ℕ := fun i => o (a i).1
    change allowed P k c
    apply (onCenters_iff (u := (Sum.inl : ℕ → Vertex ℕ)) (P := allowed P) (c := c)
      Sum.inl_injective).mp
    apply v.2 k hk _ (fun i => .inr (a i)) (fun i => .inr (mate (a i)))
    refine ⟨Sum.inl_injective.comp inj, fun i => ⟨(v.1.owner rich _).mpr ⟨_,rfl⟩,
      v.1.placed (a i)⟩, ?_⟩
    intro i j ne
    simpa only [Links, Set.mem_ofPred_eq, graph, adj,
      eq (a i) (a j) (early i) (early j), eq (a i) (mate (a j)) (early i) (early j),
      eq (mate (a i)) (a j) (early i) (early j),
      eq (mate (a i)) (mate (a j)) (early i) (early j)] using links i j ne

private theorem edge_cases (short : Short n E) {a b : Dot} (h : (tips E).Adj a b) :
    b = mate a ∨ a.1 < n ∧ b.1 < n := by
  rcases h with h | ⟨_, h | h⟩
  · exact .inl h
  · exact .inr (short (a,b) h)
  · exact .inr (short (b,a) h).symm

private theorem triangle_early (short : Short n E) {a b c : Dot} (t : Tri (tips E) a b c) :
    a.1 < n := by
  by_contra late
  have onlyMate {x : Dot} (h : (tips E).Adj a x) : x = mate a :=
    (edge_cases short h).resolve_right fun small => late small.1
  exact t.2.2.ne ((onlyMate t.1).trans (onlyMate t.2.1).symm)

/-- Each position has a double pair, so its first tip has a neighbour in a different pair. -/
private theorem pattern_early (short : Short n E) {k : ℕ} (hk : 6 ≤ k) {a : Fin k → Dot}
    (inj : Function.Injective (fun i => (a i).1))
    (links : ∀ i j, i ≠ j → Links (TrianglePattern.Single i j)
      {x | (tips E).Adj (a i) x} {x | (tips E).Adj (mate (a i)) x} (a j) (mate (a j)))
    (i : Fin k) : (a i).1 < n := by
  obtain ⟨j, ne, double⟩ := double_position hk i
  have h := links i j ne.symm
  rw [Links, ite_eq_right double] at h
  have early {b : Dot} (e : (tips E).Adj (a i) b) (pos : b.1 = (a j).1) : (a i).1 < n := by
    rcases edge_cases short e with rfl | small
    · exact (ne (inj pos.symm)).elim
    · exact small.1
  exact h.elim (fun e => early (b := a j) e.1 rfl) (fun e => early (b := mate (a j)) e.1 rfl)

/-- When all listed edges lie below n, the local checks give validity of the entire frame. -/
theorem safe_iff (rich : Rich o) (short : Short n E) :
    Safe o P n E ↔ Valid o (onCenters Sum.inl (allowed P)) (tips E) := by
  refine ⟨?_, safe_of_agree rich (fun _ _ _ _ => Iff.rfl)⟩
  rintro ⟨same, free, tests⟩
  have basic : Basic o (tips E) := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · intro a b eq e
      exact (edge_cases short e).elim id fun h => same a b h.1 h.2 eq e
    · intro a b c t
      exact free a b c (triangle_early short t) (triangle_early short t.swap)
        (triangle_early short t.flip.swap) t
  refine ⟨basic, ?_⟩
  rintro k hk c x y ⟨inj, pairs, links⟩
  choose a hc hx hy using fun i => basic.tri rich (pairs i).1 (pairs i).2
  have centers : Function.Injective (fun i => o (a i).1) :=
    fun i j e => inj ((hc i).trans ((congrArg Sum.inl e).trans (hc j).symm))
  have positions : Function.Injective (fun i => (a i).1) :=
    fun _ _ e => centers (congrArg o e)
  have localLinks (i j : Fin k) (ne : i ≠ j) : Links (TrianglePattern.Single i j)
      {z | (tips E).Adj (a i) z} {z | (tips E).Adj (mate (a i)) z} (a j) (mate (a j)) := by
    simpa only [hx, hy, Links, Set.mem_ofPred_eq, graph, adj] using links i j ne
  have early := pattern_early short hk positions localLinks
  let f : Fin k → Fin n := fun i => ⟨(a i).1, early i⟩
  have fi : Function.Injective f := fun _ _ e => positions (congrArg Fin.val e)
  have bound : k ≤ n := by simpa using Fintype.card_le_of_injective f fi
  exact ⟨fun i => o (a i).1, funext fun i => (hc i).symm,
    tests k hk bound a early centers localLinks⟩

end VCSimpler.FO.TriangleGraph.Frame.Effective
