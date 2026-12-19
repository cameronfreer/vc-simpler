module

public import VCSimpler.FO.FaceWeightPlacement

/-! # Light families after a one-vertex extension

Any light family involving the fresh vertex is inside the request. For
a transferred family the node is then inside the request too, by any
input containing the new vertex. Otherwise the node and all input
vertices are old. This gives the table and block laws from the two
pieces, with no greatest element of the order.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder

variable {M : Type} [lang.Structure M] {n m : ℕ} [NeZero n] [NeZero m] {k : ℕ}
  {o : OrderLaws M} {w : M → M} {P S : Set M} {y : M}

/-- No light pair crosses from the new vertex to the outside. -/
def Separated (n : ℕ) (y : M) (P : Set M) : Prop :=
  ∀ x, Outside n y P x → ∀ s, Threshold 0 s → ¬ Weight (n-1) y x s

theorem Bounds.separated (H : Bounds o n P P P w) (vy : Vertex (n-1) y)
    (W : WeightLaws M) : @Separated M (model n y P w) n y P := by
  intro x out s t h
  have eq := @WeightLaws.unique M (model n y P w) (H.weights vy W) _ _ _ _ _ h (Edit.mixed n y P w out)
  have he := ((o.threshold_iff 0 s).mp t).symm.trans eq
  exact (o.irrefl _ (o.trans _ _ _ (o.value_lt (Nat.zero_lt_succ n))
    (he.symm ▸ H.high x)))

theorem finiteOrder (o : OrderLaws M) (h : ℕ) : FiniteOrderLaws h M :=
  ⟨o.disjoint,o.typed,o.irrefl,o.trans,o.linear,o.threshold_mem,
    fun i _ => o.singleton i,fun i _ => o.increasing i⟩

theorem Separated.place (sep : Separated n y P) (o : OrderLaws M) (vy : Vertex (n-1) y)
    {s : M} (hs : Threshold 0 s) (vert : ∀ x ∈ S, Vertex (m-1) x)
    (light : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Weight (m-1) a b s) :
    S ⊆ {x | x ≠ y} ∨ m = n ∧ S ⊆ insert y P := by
  by_cases hy : y ∈ S
  · have eq : m = n := by
      by_contra ne
      have diff : m-1 ≠ n-1 := by have := NeZero.pos m; have := NeZero.pos n; omega
      exact o.disjoint (.vertices (m-1)) (.vertices (n-1)) (by simpa using diff) _ (vert y hy) vy
    subst m
    refine .inr ⟨rfl,?_⟩
    intro x hx
    by_cases e : x = y
    · exact .inl e
    · exact .inr (Classical.byContradiction fun out =>
        sep x ⟨vert x hx,e,out⟩ s hs (light y hy x hx (Ne.symm e)))
  · exact .inl (fun _ hx eq => hy (eq ▸ hx))

theorem Side.table (side : Side k S) (o : OrderLaws M) (le : m ≤ k)
    {l : ℕ} (bound : l ≤ (m+1)*width m) (x : Fin l → M) (t : Fin (m+1) → M)
    (ht : ∀ i, Threshold i.val (t i)) (light : Light (m-1) x (t 0)) (sub : Set.range x ⊆ S) :
    Permitted admitted (readTable x t) := by
  obtain ⟨_,D,f,rfl,p⟩ := side
  exact p.table (finiteOrder o m) le le_rfl bound x t ht light sub

theorem Separated.tables (sep : Separated n y P) (o : OrderLaws M) (vy : Vertex (n-1) y)
    (old : ∀ h, Side h {x | x ≠ y}) (req : Side k (insert y P)) (nk : n ≤ k) :
    TableLaws admitted M := by
  intro m l nz bound x t ht light
  have vert : ∀ a ∈ Set.range x, Vertex (m-1) a := by
    rintro _ ⟨j,rfl⟩
    exact light.1 j
  have pair : ∀ a ∈ Set.range x, ∀ b ∈ Set.range x, a ≠ b → Weight (m-1) a b (t 0) := by
    rintro _ ⟨j,rfl⟩ _ ⟨i,rfl⟩ ne
    exact light.2 j i (fun eq => ne (congrArg x eq))
  rcases sep.place o vy (ht 0) vert pair with left | ⟨eq,right⟩
  · exact (old m).table o le_rfl bound x t ht light left
  · exact req.table o (eq.le.trans nk) bound x t ht light right

/-- A light family fixes a single side for the node and all the inputs. -/
theorem Separated.blocks (sep : Separated n y P) (o : OrderLaws M) (vy : Vertex (n-1) y)
    (typing : RowTyping M) (maps : ∀ m [NeZero m], MapLaws m M)
    (old : ∀ h, Side h {x | x ≠ y}) (req : Side k (insert y P)) (inside : Requested n k y P)
    (m : ℕ) [NeZero m] : MapBlockLaws m M := by
  intro z t s a r hs ht tr light
  let S := Set.range (Function.uncurry a)
  have vert : ∀ x ∈ S, Vertex (m-1) x := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ((maps m).typed _ _ _ (tr i).1).choose_spec.2.2.1.2.1 j
  have pair : ∀ x ∈ S, ∀ b ∈ S, x ≠ b → Weight (m-1) x b s := by
    rintro _ ⟨j,rfl⟩ _ ⟨i,rfl⟩ ne
    exact light j i ne
  have useSide {h : ℕ} {D : Set M} (p : Side h D) (mh : m < h) (hz : z ∈ D) (sub : S ⊆ D) :
      BlockTransport m z t a r ∧ ∀ u v, Row m a u v ↔ Row (m+1) (Family.pad r) u v := by
    obtain ⟨cl,E,f,rfl,side⟩ := p
    exact side.blocks_of (finiteOrder o (m+1)) typing mh (Nat.lt_succ_self _) cl hz
      (fun i j => sub (Set.mem_range_self (i,j))) hs ht tr light
  by_cases hy : y ∈ S
  · have hit := sep.place o vy hs vert pair
    obtain ⟨eq,sub⟩ := hit.resolve_left (fun l => l hy rfl)
    subst m
    obtain ⟨⟨i,j⟩,eq⟩ := hy
    obtain ⟨lt,hz,_⟩ := inside _ _ _ (tr i) ⟨j,eq⟩
    exact useSide req lt (.inr hz) sub
  · have nz := ((maps m).typed _ _ _ (tr 0).1).choose_spec.1
    have ne : z ≠ y := fun eq => o.disjoint (.nodes m) (.vertices (n-1)) (by simp) _ nz (eq ▸ vy)
    exact useSide (old _) (Nat.lt_succ_self m) ne (fun _ hx eq => hy (eq ▸ hx))

end VCSimpler.FO.Auxiliary.FaceWeight
