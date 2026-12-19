module

public import VCSimpler.FO.FaceWeightFull

/-! # Birth requests through a one-point extension

Old requests are transported unchanged. The new point receives the whole
finite request, which covers new edges through it and all inputs of defined
transfers at it. No restriction on the sort of the new point is needed.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder Construction Restriction

variable {A M : Type} [lang.Structure A] [lang.Structure M] {n : ℕ} [NeZero n]
  {f : A → M}

/-- At an old node on an old input, totality in the matched diagram and
ambient uniqueness up to permutation recover the exact output listing. -/
theorem defined_of_match (old : FiniteLaws (n+1) A MapBlockLaws)
    (left : (diagram (n+1) (id : A → A)).Matches f)
    (o : OrderLaws M) (maps : MapLaws n M) (z : A) (a : Fin (width n) → A)
    {r : Fin (width (n+1)) → M} (d : DefinedTransfer n (f z) (f ∘ a) r) :
    ∃ b, DefinedTransfer n z a b ∧ r = f ∘ b := by
  have p := piece_of_match old left
  have lt := Nat.lt_succ_self n
  have one : 1 ≤ n+1 := Nat.succ_pos n
  obtain ⟨t,node,ht,input,_⟩ := maps.typed _ _ _ d.1
  obtain ⟨u,rfl⟩ := p.threshold (finiteOrder o (n+1)) one one ht
  have total : ∃ b, transfer n (f z) (f ∘ a) (f ∘ b) := by
    let _ := (diagram (n+1) f).model
    obtain ⟨b,hb⟩ := (p.finite.maps n lt).total z a u
      ⟨(node_iff (n+1) f n z).mpr ⟨lt,node⟩,
        (threshold_iff (n+1) f 1 u).mpr ⟨one,ht⟩,
        (edge_iff lt.le f a u).mpr input.1⟩
    exact ⟨b,((transfer_iff (n+1) f n z a b).mp hb).2⟩
  obtain ⟨b,hb⟩ := total
  obtain ⟨τ,rfl⟩ := maps.unique _ _ _ _ hb d.1
  have tr := (Restriction.defined_iff left.1 lt z a (b ∘ τ)).mpr d
  rw [← eq_diagram rfl left] at tr
  exact ⟨b ∘ τ,(Restriction.defined_iff Function.injective_id lt z a (b ∘ τ)).mp tr,rfl⟩

variable {I U X : Type} [Finite I] [Finite U] [Finite X]
  {q : ExtensionRequest I U X} {g : (U ⊕ X) ⊕ Unit → M} {path : A} {original : Set A}

/-- Propagate the birth data across a single request, retaining the exact
request set at each old point and recording the new request at the fresh point. -/
theorem Births.step (birth : Births n path original)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (left : ∀ h, (diagram h (id : A → A)).Matches f)
    (ran : Set.range f = {x | x ≠ g (.inr ())})
    (legal : q.Legal MapBlockLaws) (right : q.full.Matches g)
    (sides : FromPieces n f q g) (rows : RowsFromPieces f q g)
    (o : OrderLaws M) (maps : MapLaws n M) :
    ∃ next : Births n (f path) (f '' original),
      (∀ x, next.request (f x) = f '' birth.request x) ∧
      next.request (g (.inr ())) = Set.range g := by
  have off : g (.inr ()) ∉ Set.range f := by rw [ran]; exact fun h => h rfl
  have mem {z : M} (ne : z ≠ g (.inr ())) : z ∈ Set.range f := by rw [ran]; exact ne
  let R := Function.extend f (fun x => f '' birth.request x) (fun _ => Set.range g)
  have kept (x : A) : R (f x) = f '' birth.request x := (left n).1.extend_apply _ _ x
  have fresh : R (g (.inr ())) = Set.range g := Function.extend_apply' _ _ _ off
  have fin (z : M) : (R z).Finite := by
    by_cases eq : z = g (.inr ())
    · rw [eq,fresh]
      exact Set.finite_range _
    obtain ⟨x,rfl⟩ := mem eq
    rw [kept]
    exact (birth.finite x).image f
  refine ⟨⟨R,fin,?_,?_⟩,kept,fresh⟩
  · intro a t edge outside
    by_cases hy : g (.inr ()) ∈ Set.range a
    · refine ⟨_,hy,?_⟩
      rw [fresh]
      rcases rows n (fun _ => a) t t edge with src | src
      · obtain ⟨b,_,_,eq,_⟩ := FromSide.row src
        rw [show a = f ∘ b 0 from congrFun eq 0] at hy
        exact (off (Set.range_comp_subset_range (b 0) f hy)).elim
      let _ := q.full.model
      obtain ⟨b,_,_,eq,_⟩ := FromSide.row src
      rw [show a = g ∘ b 0 from congrFun eq 0]
      exact Set.range_comp_subset_range _ _
    have ha : Set.range a ⊆ Set.range f := fun _ hx => mem (fun eq => hy (eq ▸ hx))
    obtain ⟨b,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp ha
    have typ := rows.typing old left legal right o
    obtain ⟨u,rfl⟩ := ((piece_of_match (old n) (left n)).row_closed (finiteOrder o n)
      typ le_rfl le_rfl (a := fun _ => f ∘ b) edge).1
    have he := (edge_iff (le_refl n) f b u).mpr edge
    rw [← eq_diagram rfl (left n)] at he
    have prev : MapClause.EdgeAt n b u := (edge_iff (le_refl n) (id : A → A) b u).mp he
    rw [Set.range_comp] at outside ⊢
    obtain ⟨x,hx,sub⟩ := birth.added b u prev (fun hs => outside (Set.image_mono hs))
    refine ⟨f x,Set.mem_image_of_mem f hx,?_⟩
    rw [kept]
    exact Set.image_mono sub
  · intro z ne a r d orig
    by_cases eq : z = g (.inr ())
    · subst z
      rw [fresh]
      rcases sides _ _ _ d with src | src
      · obtain ⟨w,_,_,hw,_⟩ := FromSide.tr src
        exact (off ⟨w,hw.symm⟩).elim
      let _ := q.full.model
      obtain ⟨_,b,_,_,rfl,_⟩ := FromSide.tr src
      exact Set.range_comp_subset_range b g
    obtain ⟨w,rfl⟩ := mem eq
    have ha := orig.trans (Set.image_subset_range f original)
    obtain ⟨b,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp ha
    obtain ⟨c,prev,_⟩ := defined_of_match (old _) (left _) o maps w b d
    rw [Set.range_comp] at orig
    rw [kept,Set.range_comp]
    exact Set.image_mono (birth.off_path w (fun h => ne (congrArg f h)) b c prev
      ((Set.image_subset_image_iff (left n).1).mp orig))

end VCSimpler.FO.Auxiliary.FaceWeight
