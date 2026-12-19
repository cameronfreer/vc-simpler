module

public import VCSimpler.FO.FaceStepPaste
public import VCSimpler.FO.FaceStepNode
public import VCSimpler.FO.FaceStepTags

/-! # One S5 witness over an arbitrary initial carrier

New nodes use the prescribed similarities to the finite root. For a
new vertex we choose the mixed weights after defining the maps. Both
extensions preserve the entire old structure and its order sort.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction
open UnsignedCode.ForRule (pack tableSymbol)
open Construction.Paste (Tag tag NewInput CommonInput)

noncomputable section
variable {A B M : Type} [lang.Structure A] [lang.Structure B] {k : ℕ}
  {f : A → M} {g : B → M}
  {I U X : Type} [Finite I] [Finite U] [Finite X] {q : ExtensionRequest I U X}
  {v : (U ⊕ X) ⊕ Unit → M}

namespace FixedOrder

variable {path : ℕ → A} {original : Set A} {J : Type}

/-- The information retained after the mixed weights have been fixed. -/
structure Done (f : A → M) (q : ExtensionRequest I U X)
    (v : (U ⊕ X) ⊕ Unit → M) [lang.Structure M] : Prop where
  inj : Function.Injective f
  left : ∀ {n} (r : lang.Relations n) (a : Fin n → A), RelMap r (f ∘ a) ↔ RelMap r a
  right : q.full.Matches v
  ord : OrderLaws M
  orders : ∀ x : M, InOrder x → x ∈ Set.range f
  laws : ∀ h, FiniteLaws h M MapBlockLaws
  rows : RowsFromPieces f q v
  transfers : ∀ n [NeZero n], FromPieces n f q v

theorem Frame.finish [lang.Structure M] (P : Frame f q v)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (legal : q.Legal MapBlockLaws) (ran : Set.range f = {x | x ≠ v (.inr ())})
    (birth : ∀ n [NeZero n], Births n (path n) original)
    (tags : ∀ n [NeZero n], Tags n (path n) original J) :
    ∃ _ : lang.Structure M, Done f q v := by
  have left (h) : (diagram h (id : A → A)).Matches f :=
    ⟨P.inj,fun r a => P.left r.val.2 a⟩
  cases eq : q.sort (.inr ()) with
  | order => exact (q.nonorder _ eq).elim
  | nodes i =>
    have all := one_node_full old left ran legal eq P.right P.transfers P.rows
      P.ord P.nodes P.weights P.maps
    exact ⟨_,P.inj,P.left,P.right,P.ord,P.orders,all,P.rows,P.transfers⟩
  | vertices i =>
    let y := v (.inr ())
    let S := Set.range (v ∘ (Sum.inl : U ⊕ X → (U ⊕ X) ⊕ Unit))
    obtain ⟨w,_,o,laws,right,_⟩ := one_vertex_full (birth (i+1)) (tags (i+1)) old left
      ran legal eq P.right (P.transfers _) P.rows P.ord P.nodes P.weights P.maps
    have off : y ∉ Set.range f := by rw [ran]; exact fun h => h rfl
    have keep {n} (r : lang.Relations n) (a : Fin n → A) :=
      (Edit.on_side (i+1) y S w r (f ∘ a) (.inl
        (fun h => off (Set.range_comp_subset_range a f h)))).trans (P.left r a)
    have rows := P.rows.edit (i+1) y S w
    have sides (n) [NeZero n] := show letI := FaceWeight.model (i+1) y S w; FromPieces n f q v from
      fun z a b d => P.transfers n z a b ((Edit.defined (i+1) y S w z a b).mp d)
    have inj := P.inj
    have orders := P.orders
    let _ := FaceWeight.model (i+1) y S w
    exact ⟨_,inj,keep,right,o,orders,laws,rows,sides⟩

variable {u : U → A} {x : X → A}

/-- Realize a legal request with exactly one new element. Its finite
support is the request itself, and all previous supports are unchanged. -/
theorem step (o : OrderLaws A) (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (birth : ∀ n [NeZero n], Births n (path n) original)
    (tags : ∀ n [NeZero n], Tags n (path n) original J)
    (legal : q.Legal MapBlockLaws) (ord : q.Ordered u)
    (sorts : ∀ i, InSort (q.sort (.inl i)) (x i))
    (m : q.root.Matches (Sum.elim (u ∘ q.old) x)) :
    ∃ _ : lang.Structure (Option A),
      Done some q (witness (Sum.elim u x)) ∧
      ∀ n [NeZero n], ∃ b : Births n (some (path n)) (some '' original),
        (∀ a, b.request (some a) = some '' (birth n).request a) ∧
          b.request none = Set.range (witness (Sum.elim u x)) := by
  have ran : Set.range some = {a : Option A | a ≠ witness (Sum.elim u x) (.inr ())} := by
    ext a
    cases a <;> simp [witness]
  obtain ⟨S,P⟩ := paste o old legal (fit (old _) legal ord sorts m) ran
  obtain ⟨T,B⟩ := P.finish old legal ran birth tags
  refine ⟨T,B,?_⟩
  intro n nz
  exact (birth n).step old (fun _ => ⟨B.inj,fun r a => B.left r.val.2 a⟩) ran legal
    B.right (B.transfers n) B.rows B.ord ((B.laws (n+1)).maps n (Nat.lt_succ_self n))

end FixedOrder
end
end VCSimpler.FO.Auxiliary.FaceWeight
