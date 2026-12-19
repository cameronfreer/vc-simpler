module

public import VCSimpler.NeighborCopy
public import VCSimpler.PairEscape

/-! # Finding fresh neighbors with the same singleton back-and-forth type

At a flat determining chart the model has a determining singleton.
At a nonflat one we move an entire determining chart. In a generic
model the one-point diagram already determines the back-and-forth type.
-/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context Set

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {n m : ℕ} {A : Chart (Fin n) ξ} {B : Chart (Fin m) ξ}
  {xs : Fin n → M} {ys : Fin m → M} {f : Fin n ↪ Fin m}

private theorem det_restrict (law : Lawful ξ l) (o : Occurs l B ys)
    (e : A.Embeds B f) :
    Determines l (range (ys ∘ f)) ξ ↔ Determines l (range ys) ξ ∧ B.Fixed f := by
  let C : Context ξ l := ⟨_, A, _, o.pull law e⟩
  let D : Context ξ l := ⟨_, B, _, o⟩
  have cd : C ≤ D := range_comp_subset_range f ys
  have eq : Context.inclusion cd = ⇑f := by
    funext i
    exact D.injective law (point_inclusion cd i)
  have h := determines_factor law cd
  unfold Context.Minimal at h
  rw [indices_inclusion law cd, eq] at h
  simpa only [Fixed, carrier, Finset.map_eq_image] using! h

private theorem flat_point (r : Receiver ξ l) (o : Occurs l A xs)
    (det : Determines l (range xs) ξ) (flat : A.Flat) :
    ∃ x : M, Determines l (range (fun _ : Fin 1 => x)) ξ := by
  rcases Nat.eq_zero_or_pos A.topGrade with zero | pos
  · have h := (det_restrict r.1 o (Generic.empty_embeds A (emptyMap n))).mpr
      ⟨det, (fixed_empty_iff ..).mpr zero⟩
    have := r.1.infinite
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    exact ⟨x, h.larger (by rintro _ ⟨i,_⟩; exact Fin.elim0 i)⟩
  obtain ⟨_,_,_,g,ea,eb,ma,mb⟩ := mutual_point (d := ⟨_,pos⟩) flat rfl
  obtain ⟨zs,hz,sub⟩ := r.copy ea ma o
  have h := (det_restrict r.1 hz eb).mpr ⟨det.larger sub, mb⟩
  exact ⟨zs (g 0), h.larger (by rintro _ ⟨i,rfl⟩; exact ⟨0, by rw [Subsingleton.elim i 0]; rfl⟩)⟩

private def Fresh (P : M → Prop) : Prop :=
  ∀ x, P x → ∀ S : Set M, S.Finite → ∃ y, y ∉ S ∧ (pairGraph M).Adj x y ∧ P y ∧
    BFEquiv (L := chartLanguage) (ω + ω : Ordinal.{0}) 1 (fun _ => x) (fun _ => y)

private theorem linked_out (law : Lawful ξ l) (o : Occurs l B ys)
    {i : Fin m} {j : Fin m} {P : BaseChart 2} {S : Set M} {x : M}
    (e : ys ∘ f = xs) (link : P.Fits B.base ![i,j]) (out : j ∉ carrier f)
    (sub : S ⊆ range xs) (xi : ys i = x) : ys j ∉ S ∧ (pairGraph M).Adj x (ys j) := by
  have diag := diagram_of_names law o.1
  have names := (diag.2 2 P ![i,j]).mpr link
  rw [show ys ∘ ![i,j] = ![x, ys j] by funext k; fin_cases k <;> simp [xi]] at names
  refine ⟨?_, ?_, .inl ⟨_, names⟩⟩
  · intro mem
    obtain ⟨k,hk⟩ := sub mem
    have h := diag.1 ((congrFun e k).trans hk)
    exact out (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, h⟩)
  · intro eq
    exact (show (0 : Fin 2) ≠ 1 by decide) ((diagram_of_names law names).1 eq)

private theorem simple_fresh (r : Receiver ξ l) :
    Fresh (fun x : M => Determines l (range (fun _ : Fin 1 => x)) ξ ∨
      ∃ K, ExactAbove l ∅ (boundedClass ξ K)) := by
  intro x good S fin
  obtain ⟨A, ox⟩ := singleton_occurs r.1 x
  let X : Context ξ l := ⟨_, A, _, ox⟩
  let := fin.fintype
  obtain ⟨C, sub⟩ := exists_cover r.1 (Sum.elim X.point (Subtype.val : S → M))
  have xc : X ≤ C := by rintro _ ⟨i,rfl⟩; exact sub ⟨.inl i,rfl⟩
  have inside : S ⊆ range C.point := fun z hz => sub ⟨.inr ⟨z,hz⟩,rfl⟩
  let e : Fin 1 ↪ Fin C.size := ⟨Context.inclusion xc, (chart_fits r.1 xc).1⟩
  have back : C.point ∘ e = fun _ => x := funext (point_inclusion xc)
  obtain ⟨D,P,h,mn,link,right⟩ := simple_neighbor C.chart (e 0)
  obtain ⟨g,last,emb,fix⟩ := right A e rfl (chart_embeds r.1 xc)
  obtain ⟨ys,o,eq⟩ := r.one.extend r.1 h (fun _ => mn) le_top C.occurs
  have out : Fin.last C.size ∉ carrier (Fin.castAddEmb (n := C.size) 1) := by
    rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last i hi
  have left : ys (Fin.castAdd 1 (e 0)) = x := (congrFun eq _).trans (congrFun back 0)
  have yh := linked_out r.1 o eq link out inside left
  have gy : ys ∘ g = (fun _ => ys (Fin.last C.size)) := by
    funext i
    rw [Function.comp_apply, Subsingleton.elim i 0,last]
  have oy := o.pull r.1 emb
  rw [gy] at oy
  refine ⟨_, yh.1, yh.2, ?_⟩
  rcases good with det | ⟨K,ex⟩
  · have hdet := (det_restrict r.1 C.occurs (show A.Embeds C.chart e from chart_embeds r.1 xc)).mp
      (back.symm ▸ det)
    have dy := (det_restrict r.1 o emb).mpr
      ⟨hdet.1.larger (by rw [← eq]; exact range_comp_subset_range ..), fix hdet.2⟩
    rw [gy] at dy
    exact ⟨.inl dy, (compare_exact_above r.1 r.1 (exact_above_determining r det)
      (exact_above_determining r dy) A _ _ ox oy (Subset.refl _) (Subset.refl _)).2 _⟩
  · exact ⟨.inr ⟨K,ex⟩, (compare_exact_above r.1 r.1 ex ex A _ _ ox oy
      (empty_subset _) (empty_subset _)).2 _⟩

private theorem nonflat_fresh (r : Receiver ξ l) (A : Context ξ l)
    (det : Determines l (range A.point) ξ) (low : ¬ A.chart.Flat) :
    Fresh (fun _ : M => True) := by
  intro x _ S fin
  let := fin.fintype
  obtain ⟨C, sub⟩ := exists_cover r.1 (Sum.elim A.point
    (Sum.elim (Subtype.val : S → M) (fun _ : Unit => x)))
  have ac : A ≤ C := by rintro _ ⟨i,rfl⟩; exact sub ⟨.inl i,rfl⟩
  have inside : S ⊆ range C.point := fun z hz => sub ⟨.inr (.inl ⟨z,hz⟩),rfl⟩
  obtain ⟨i,hi⟩ := sub (show x ∈ _ from ⟨.inr (.inr ()),rfl⟩)
  have m := ((determines_factor r.1 ac).mp det).2
  unfold Context.Minimal at m
  rw [indices_inclusion r.1 ac] at m
  have fixed := (chart_embeds r.1 ac).fixed_flat (by
    simpa only [Fixed,carrier,Finset.map_eq_image] using! m)
  obtain ⟨_,G,f,g,P,h,h',mn,mn',out,link⟩ := nonflat_neighbor (mt fixed.mpr low) i
  obtain ⟨zs,o,eq⟩ := r.one.extend r.1 h (fun _ => mn) le_top C.occurs
  have yd := linked_out r.1 o eq link out inside ((congrFun eq i).trans hi)
  have dc : Determines l (range C.point) ξ := det.larger ac
  have dg := (det_restrict r.1 o h').mpr
    ⟨dc.larger (by rw [← eq]; exact range_comp_subset_range ..),mn'⟩
  have both := (compare_exact_above r.1 r.1 (exact_above_determining r dc)
    (exact_above_determining r dg) C.chart _ _ C.occurs (o.pull r.1 h')
    (Subset.refl _) (Subset.refl _)).2 (ω + ω)
  refine ⟨_, yd.1, yd.2, trivial, ?_⟩
  rw [← hi]
  exact both.comp (fun _ => i)

/-- A terminal receiver has a nonempty set of points from which we can
walk indefinitely by fresh edges preserving the singleton type. -/
theorem terminal_triple (r : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ)) (k : ℕ) :
    ∃ x y z : M, k < (pairGraph M).dist x y ∧ k < (pairGraph M).dist x z ∧
      k < (pairGraph M).dist y z ∧ (pairGraph M).dist x z ≠ (pairGraph M).dist y z ∧
      BFEquiv (L := chartLanguage) (ω + ω : Ordinal.{0}) 1 (fun _ => x) (fun _ => y) := by
  have := r.1.infinite
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨s,key⟩ := terminal_key r terminal
  rcases s with ⟨_,A⟩ | K
  · obtain ⟨xs,o,det⟩ := key
    by_cases flat : A.Flat
    · obtain ⟨y,dy⟩ := flat_point r o det flat
      exact escape_triple r.1 ⟨y,.inl dy⟩ (simple_fresh r) k
    · exact escape_triple r.1 ⟨x,trivial⟩ (nonflat_fresh r ⟨_,A,xs,o⟩ det flat) k
  · exact escape_triple r.1 ⟨x,.inr ⟨K,key⟩⟩ (simple_fresh r) k

end VCSimpler.Reading
