module

public import VCSimpler.FO.AuxiliaryDisjointDiagram

/-! # Fresh copies of prescribed blocks in a model of S

Match a finite diagram after adjoining an entire light block. The
realized family is indexed by the given block, with no reindexing of
its points, and the rows are read on arbitrary enumerations.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.DisjointBlock

open FirstOrder FirstOrder.Language Finset UnsignedCode
open TableCode (mask)

variable {M : Type} [lang.Structure M] [DecidableEq M] {n k : ℕ} [NeZero n]
  {p : Data (Fin k)} {S : Set M} {d : M}

/-- The induced block on the vertex union. All selected nodes at the
next level act there by the undefined tuple. -/
structure Isolated (dst : Laws M) (n : ℕ) [NeZero n] (S : Set M) (d : M)
    (p : Data (Fin k)) (s : Fin k → Finset M) : Prop where
  valid : Presentation n p s
  above : Below (dst.order.value n) d
  vertices : ∀ x ∈ univ.biUnion s, Vertex (n-1) x
  light : LightSet (n-1) (↑(univ.biUnion s) : Set M)
  fresh : Disjoint (↑(univ.biUnion s) : Set M) S
  cross : ∀ x ∈ S, Vertex (n-1) x → ∀ y ∈ univ.biUnion s, Weight (n-1) x y d
  undefined : ∀ z ∈ S, Node n z → ∀ (a : Fin (width n) → M) i,
    univ.image a = s i → transfer n z a (fun _ => z)
  read : ∀ a : Family n (width n) M, (∀ r, univ.image (a r) ⊆ univ.biUnion s) →
    ∀ u v, Row n a u v ↔ ∃ b : Fin n → Fin k, (∀ r, univ.image (a r) = s (b r)) ∧
      u = dst.order.value (p.grade (mask b)) ∧ v = dst.order.value (p.row (mask b) (b 0))

section Match

attribute [local instance] inst

variable {A : Type} [lang.Structure A] [P : Base A n] {C : Copy n p}
  {g : Space A C → M} (mg : (Restriction.diagram (n+1) (id : Space A C → Space A C)).Matches g)

include mg

omit [DecidableEq M] in
private theorem matched_value (dst : Laws M) {i} (hi : i ≤ n) {x : Space A C}
    (h : Threshold i x) : g x = dst.order.value i := by
  apply (dst.order.threshold_iff _ _).mp
  refine ((Restriction.threshold_iff (n+1) g i x).mp ?_).2
  rw [← Restriction.eq_diagram (h := n+1) rfl mg]
  exact (Restriction.threshold_iff _ id i x).mpr ⟨by omega,h⟩

omit [DecidableEq M] in
private theorem matched_row (a : Family n (width n) (Space A C)) (u v : Space A C) :
    Row n (fun r => g ∘ a r) (g u) (g v) ↔ Row n a u v := by
  have h := Restriction.row_iff (n+1) g n a u v
  rw [← Restriction.eq_diagram (h := n+1) rfl mg, and_iff_right (Nat.le_succ n)] at h
  exact h.symm.trans ((Restriction.row_iff _ id n a u v).trans (and_iff_right (Nat.le_succ n)))

private theorem matched_source (a : Fin (width n) → Fin C.m) (i : Fin k) :
    Source C (Sum.inr ∘ a : Fin (width n) → Space A C) i ↔
      univ.image (g ∘ Sum.inr ∘ a) = (C.s i).image (g ∘ Sum.inr) := by
  rw [source_iff,← Function.comp_assoc,← image_image,
    (image_injective (mg.1.comp Sum.inr_injective)).eq_iff]

private theorem matched_read (dst : Laws M) (a : Family n (width n) (Fin C.m)) (u v : M) :
    Row n (fun r => g ∘ Sum.inr ∘ a r) u v ↔ ∃ b : Fin n → Fin k,
      (∀ r, univ.image (g ∘ Sum.inr ∘ a r) = (C.s (b r)).image (g ∘ Sum.inr)) ∧
      u = dst.order.value (p.grade (mask b)) ∧
      v = dst.order.value (p.row (mask b) (b 0)) := by
  have get (i) (hi : i ≤ n) : ∃ x : Space A C, Threshold i x := by
    obtain ⟨x,hx,_⟩ := P.laws.order.singleton i (hi.trans P.level)
    exact ⟨_,(th _ _).mpr ⟨x,rfl,hx⟩⟩
  have test (x y : Space A C) := (matched_row mg (fun r => Sum.inr ∘ a r) x y).trans
    (rowInside _ ⟨_,rfl⟩ _ _)
  constructor
  · intro h
    obtain ⟨_,_,⟨i,_,hi,hu⟩,⟨j,_,hj,hv⟩⟩ := dst.typing _ _ _ _ h
    obtain ⟨x,hx⟩ := get i hi
    obtain ⟨y,hy⟩ := get j hj
    obtain rfl : u = g x := ((dst.order.threshold_iff i _).mp hu).trans
      (matched_value mg dst hi hx).symm
    obtain rfl : v = g y := ((dst.order.threshold_iff j _).mp hv).trans
      (matched_value mg dst hj hy).symm
    obtain ⟨b,hb,tx,ty⟩ := (test x y).mp h
    obtain ⟨_,le,top⟩ := bounds (D := p) b
    exact ⟨b,fun r => (matched_source mg _ _).mp (hb r),matched_value mg dst top tx,
      matched_value mg dst (le.trans top) ty⟩
  · rintro ⟨b,hb,rfl,rfl⟩
    obtain ⟨_,le,top⟩ := bounds (D := p) b
    obtain ⟨x,hx⟩ := get _ top
    obtain ⟨y,hy⟩ := get _ (le.trans top)
    rw [← matched_value mg dst top hx,← matched_value mg dst (le.trans top) hy]
    exact (test x y).mpr ⟨b,fun r => (matched_source mg _ _).mpr (hb r),hx,hy⟩

/-- Read off the new block in ambient coordinates from a match, preserving
the chosen cross-weight and the action of every selected node. -/
theorem of_match (dst : Laws M) (above : Below (dst.order.value n) d)
    (high : g (.inl P.high) = d)
    (ve : ∀ x ∈ S, Vertex (n-1) x → ∃ b : A, g (.inl b) = x ∧ Vertex (n-1) b)
    (no : ∀ z ∈ S, Node n z → ∃ w : A, g (.inl w) = z ∧ Node n w) :
    Isolated dst n S d p (fun i => (C.s i).image (g ∘ Sum.inr)) := by
  let f : Fin C.m → M := g ∘ Sum.inr
  let s := fun i => (C.s i).image f
  have eq := Restriction.eq_diagram (h := n+1) rfl mg
  have cover : univ.biUnion s = univ.image f := by
    unfold s
    rw [← biUnion_image,C.cover]
  have vert (i : Fin C.m) : Vertex (n-1) (f i) := by
    refine ((Restriction.vertex_iff (n+1) g (n-1) (.inr i)).mp ?_).2
    rw [← eq]
    exact (Restriction.vertex_iff _ id _ _).mpr ⟨by omega,
      (DisjointBlock.vert _ _).mpr (.inr ⟨rfl,i,rfl⟩)⟩
  have vertices : ∀ x ∈ univ.biUnion s, Vertex (n-1) x := by
    rw [cover]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vert i
  have wgt (x y : Space A C) (t : A) (hw : Weight (n-1) x y (.inl t)) :
      Weight (n-1) (g x) (g y) (g (.inl t)) := by
    refine ((Restriction.weight_iff (n+1) g (n-1) x y (.inl t)).mp ?_).2
    rw [← eq]
    exact (Restriction.weight_iff (n+1) id _ _ _ _).mpr ⟨by omega,hw⟩
  have factor (a : Fin (width n) → M) (sub : univ.image a ⊆ univ.biUnion s) :
      ∃ b, a = g ∘ Sum.inr ∘ b := by
    rw [cover] at sub
    choose b _ hb using fun i => mem_image.mp (sub (mem_image_of_mem a (mem_univ i)))
    exact ⟨b,funext fun i => (hb i).symm⟩
  refine ⟨C.valid.push (mg.1.comp Sum.inr_injective),above,vertices,?_,?_,?_,?_,?_⟩
  · apply (dst.weights.light_iff_pairs dst.order vertices).mpr
    intro x hx y hy ne
    rw [cover] at hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [← matched_value mg dst (Nat.zero_le _) ((th 0 _).mpr ⟨_,rfl,P.zero⟩)]
    exact wgt (.inr i) (.inr j) _ ((wt _ _ _ _).mpr
      (.inr ⟨rfl,⟨trivial,trivial,fun e => ne (congrArg g e),.inl rfl⟩,rfl⟩))
  · apply Set.disjoint_left.mpr
    intro x hx mem
    obtain ⟨a,e,_⟩ := ve _ mem (vertices x hx)
    change x ∈ univ.biUnion s at hx
    rw [cover] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    cases mg.1 e
  · intro x hx vx y hy
    obtain ⟨a,rfl,va⟩ := ve _ hx vx
    change y ∈ univ.biUnion s at hy
    rw [cover] at hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [← high]
    exact wgt (.inl a) (.inr i) _ ((wt _ _ _ _).mpr
      (.inr ⟨rfl,⟨va,trivial,by simp,.inr rfl⟩,rfl⟩))
  · intro z hz nz a i ha
    obtain ⟨w,rfl,hw⟩ := no _ hz nz
    obtain ⟨b,rfl⟩ := factor a (ha.le.trans (subset_biUnion_of_mem s (mem_univ i)))
    refine ((Restriction.transfer_iff (n+1) g n (.inl w) (Sum.inr ∘ b)
      (fun _ => .inl w)).mp ?_).2
    rw [← eq]
    exact (Restriction.transfer_iff _ id _ _ _ _).mpr
      ⟨Nat.lt_succ_self _,transferNew hw ((matched_source mg b i).mpr ha)⟩
  · intro a sub u v
    choose b hb using fun r => factor (a r) (sub r)
    obtain rfl : a = fun r => g ∘ Sum.inr ∘ b r := funext hb
    exact matched_read mg dst b u v

end Match

open FiniteClosure

/-- S5 realizes any admitted block of size at most n, disjoint from
arbitrary finite parameters and separated by any specified high value. -/
theorem exists_isolated (dst : Laws M) (n : ℕ) [NeZero n] (hp : Admissible p)
    (bound : k ≤ n) (fin : S.Finite) (above : Below (dst.order.value n) d) :
    ∃ s, Isolated dst n S d p s := by
  obtain ⟨C⟩ := exists_copy hp bound
  let l := dst.toLocalLaws
  let T := insert d (S ∩ {x | Retained (n+1) x})
  let D := carrier (n+1) T
  have ft : T.Finite := (fin.inter_of_left _).insert _
  have keep : ∀ x ∈ T, Retained (n+1) x := by
    rintro _ (rfl|⟨_,h⟩)
    · exact .inl (l.order.typed _ _ above).2
    · exact h
  have c : ClosedThrough (n+1) D := carrier_closed l _ _
  let _ : Finite D := (carrier_finite l (n+1) ft).to_subtype
  let f : D → M := Subtype.val
  let _ := (Restriction.diagram (n+1) f).model
  let w : D := ⟨d,subset_carrier _ T (Set.mem_insert _ _)⟩
  let t : D := ⟨l.order.value n,c.threshold n (Nat.le_succ _) _ (l.order.threshold_value n)⟩
  let B := Base.of_high (Restriction.of_closed dst c) (Nat.le_succ n) w
    ⟨t,(Restriction.threshold_iff _ f _ _).mpr ⟨Nat.le_succ _,l.order.threshold_value n⟩,
      (Restriction.below_iff _ f _ _).mpr above⟩
  have kr (x : D) : Retained (n+1) x :=
    (Restriction.retained_iff _ f _).mpr (carrier_retained l keep _ x.property)
  have mf : (Restriction.diagram (n+1) (id : D → D)).Matches f := by
    refine ⟨Subtype.val_injective,fun s a => ?_⟩
    exact ((Restriction.rel_iff (n+1) f s.val.2 a).trans (and_iff_right s.property)).symm
  obtain ⟨g,mg,old⟩ := realize (P := B) (C := C) dst kr mf
  refine ⟨_,of_match (P := B) mg dst above (old _) ?_ ?_⟩
  · intro x hx vx
    have le : n-1 < n+1 := by omega
    let a : D := ⟨x,subset_carrier _ T (.inr ⟨hx,.inr (.inr ⟨_,le,vx⟩)⟩)⟩
    exact ⟨a,old a,(Restriction.vertex_iff _ f _ a).mpr ⟨le,vx⟩⟩
  · intro z hz nz
    let a : D := ⟨z,subset_carrier _ T (.inr ⟨hz,.inr (.inl ⟨_,Nat.lt_succ_self n,nz⟩)⟩)⟩
    exact ⟨a,old a,(Restriction.node_iff _ f _ a).mpr ⟨Nat.lt_succ_self _,nz⟩⟩

variable {dst : Laws M} {s : Fin k → Finset M}

namespace Isolated

variable (h : Isolated dst n S d p s)
include h

theorem read_indices (b : Fin n → Fin k) (a : Family n (width n) M)
    (ha : ∀ r, univ.image (a r) = s (b r)) (u v : M) :
    Row n a u v ↔ u = dst.order.value (p.grade (mask b)) ∧
      v = dst.order.value (p.row (mask b) (b 0)) := by
  rw [h.read a (fun r => (ha r).le.trans (subset_biUnion_of_mem s (mem_univ _)))]
  refine ⟨?_,fun hv => ⟨b,ha,hv⟩⟩
  rintro ⟨c,hc,hv⟩
  obtain rfl : c = b := funext fun r => h.valid.inj ((hc r).symm.trans (ha r))
  exact hv

theorem edge_iff (a : Fin (width n) → M) (sub : univ.image a ⊆ univ.biUnion s) :
    MapClause.EdgeAt n a (dst.order.value 1) ↔ ∃ i, univ.image a = s i := by
  constructor
  · intro e
    obtain ⟨b,hb,_⟩ := (h.read (fun _ => a) (fun _ => sub) _ _).mp e
    exact ⟨b 0,hb 0⟩
  · rintro ⟨i,hi⟩
    exact (h.read_indices (fun _ => i) (fun _ => a) (fun _ => hi) _ _).mpr
      ((diagonal p dst.order.value (n := n) i _ _).mpr ⟨rfl,rfl⟩)

/-- The actual edges on the support are exactly the prescribed ones. -/
theorem edges : edgesOn dst.toLocalLaws n (univ.biUnion s) = univ.image s := by
  ext B
  rw [mem_edgesOn,mem_image]
  constructor
  · rintro ⟨sub,a,ha,rfl⟩
    obtain ⟨i,hi⟩ := (h.edge_iff a sub).mp ha
    exact ⟨i,mem_univ _,hi.symm⟩
  · rintro ⟨i,_,rfl⟩
    obtain ⟨a,ha⟩ : ∃ a : Fin (width n) → M, univ.image a = s i := by
      rw [← h.valid.card i]
      refine ⟨index (s i),?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact ((s i).equivFin.symm j).property
      · intro hx
        exact mem_image.mpr ⟨(s i).equivFin ⟨x,hx⟩,mem_univ _,by simp [index]⟩
    have sub := subset_biUnion_of_mem s (mem_univ i)
    exact ⟨sub,a,(h.edge_iff a (ha.le.trans sub)).mpr ⟨i,ha⟩,ha⟩

/-- No isolated vertices have been left over in the realized copy. -/
theorem covered :
    (edgesOn dst.toLocalLaws n (univ.biUnion s)).biUnion id = univ.biUnion s := by
  rw [h.edges,image_biUnion]
  rfl

noncomputable def equiv : Fin k ≃ ↥(edgesOn dst.toLocalLaws n (univ.biUnion s)) := by
  let f : Fin k → ↥(edgesOn dst.toLocalLaws n (univ.biUnion s)) :=
    fun i => ⟨s i,by rw [h.edges]; exact mem_image_of_mem s (mem_univ i)⟩
  refine Equiv.ofBijective f ⟨fun i j e => h.valid.inj (congrArg Subtype.val e),?_⟩
  rintro ⟨B,mem⟩
  rw [h.edges] at mem
  obtain ⟨i,_,hi⟩ := mem_image.mp mem
  exact ⟨i,Subtype.ext hi⟩

/-- The original data and indexing are definitionally the ones in this
decoding, including for the empty block. -/
noncomputable def decode : DecodedBlock dst.toLocalLaws n (univ.biUnion s) where
  k := k
  bound := h.valid.bound
  p := p
  admissible := h.valid.admissible
  edge := h.equiv
  part := h.valid.part
  size := h.valid.size
  read := h.read_indices

theorem decode_edge (i : Fin k) : (h.decode.edge i).val = s i := rfl

/-- Closed embeddings restrict a copy without introducing any additional
edge on the smaller vertex union. -/
theorem restrict {j : ℕ} {q : Data (Fin j)} (e : UnsignedCode.Embedding q p) :
    Isolated dst n S d q (s ∘ e) := by
  have sub : univ.biUnion (s ∘ e) ⊆ univ.biUnion s :=
    biUnion_subset.mpr fun i _ => subset_biUnion_of_mem s (mem_univ (e i))
  refine ⟨h.valid.restrict e,h.above,fun x hx => h.vertices x (sub hx),
    fun x hx y hy => h.light x (sub hx) y (sub hy),h.fresh.mono_left (coe_subset.mpr sub),
    fun x hx vx y hy => h.cross x hx vx y (sub hy),
    fun z hz nz a i ha => h.undefined z hz nz a (e i) ha,?_⟩
  intro a ha u v
  rw [h.read a (fun r => (ha r).trans sub)]
  have entry (b : Fin n → Fin j) :
      (u = dst.order.value (q.grade (mask b)) ∧ v = dst.order.value (q.row (mask b) (b 0))) ↔
      (u = dst.order.value (p.grade (mask (e ∘ b))) ∧
        v = dst.order.value (p.row (mask (e ∘ b)) (e (b 0)))) := by
    rw [← e.grade,← e.row,mask,mask,map_eq_image,image_image]
  constructor
  · rintro ⟨b,hb,vals⟩
    have inside (r) : b r ∈ e.range := by
      apply (h.valid.part _).mp e.image_part
      rw [map_eq_image,image_biUnion,← hb]
      exact ha r
    choose c _ hc using fun r => mem_map.mp (inside r)
    obtain rfl : b = e ∘ c := funext fun r => (hc r).symm
    exact ⟨c,hb,(entry c).mpr vals⟩
  · rintro ⟨b,hb,vals⟩
    exact ⟨e ∘ b,hb,(entry b).mp vals⟩

theorem no_moves {z : M} (mem : z ∈ S) (hz : Node n z) (i : Fin k) (B : Finset M) :
    ¬ Survival.Moves n z (s i) B := by
  rintro ⟨a,y,tr,e,_⟩
  obtain ⟨_,eq⟩ := (dst.maps n).unique _ _ _ _ (h.undefined z mem hz a i e) tr.1
  exact tr.2 eq

theorem empty_step {z : M} (mem : z ∈ S) (hz : Node n z) :
    Survival.Step n z (univ.biUnion s) ∅ := by
  intro x
  constructor
  · simp
  · rintro ⟨b,y,tr,sub,_⟩
    obtain ⟨i,hi⟩ := (h.edge_iff b ((Survival.sub_image _).mpr sub)).mp (Survival.source dst tr).1
    exact (h.no_moves mem hz i _ ⟨b,y,tr,hi,rfl⟩).elim

/-- High cross-weights prevent every mixed edge. -/
theorem edges_union (U : Finset M) (sub : (U : Set M) ⊆ S) :
    edgesOn dst.toLocalLaws n (U ∪ univ.biUnion s) =
      edgesOn dst.toLocalLaws n U ∪ univ.image s := by
  ext B
  rw [mem_union]
  constructor
  · intro hb
    obtain ⟨le,b,eb,rfl⟩ := (mem_edgesOn _).mp hb
    by_cases hs : univ.image b ⊆ U
    · exact .inl ((mem_edgesOn _).mpr ⟨hs,b,eb,rfl⟩)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hs
    have fresh := (mem_union.mp (le hx)).resolve_left hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have small : univ.image b ⊆ univ.biUnion s := by
      intro x hx
      apply (mem_union.mp (le hx)).resolve_left
      intro old
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      have ty := dst.typing n _ _ _ eb
      have w := h.cross _ (sub old) (ty.vertex 0 j) _ fresh
      have ne := (dst.weights.typed _ _ _ _ w).2.2.1
      have eq := dst.weights.unique _ _ _ _ _ w
        (ty.light _ (dst.order.threshold_value 0) 0 j 0 i ne)
      have lt := dst.order.trans _ _ _ (dst.order.value_lt (NeZero.pos n)) h.above
      rw [eq] at lt
      exact dst.order.irrefl _ lt
    exact .inr (by rw [← h.edges]; exact (mem_edgesOn _).mpr ⟨small,b,eb,rfl⟩)
  · rw [← h.edges]
    rintro (old|new)
    · obtain ⟨ss,edge⟩ := (mem_edgesOn _).mp old
      exact (mem_edgesOn _).mpr ⟨ss.trans subset_union_left,edge⟩
    · obtain ⟨ss,edge⟩ := (mem_edgesOn _).mp new
      exact (mem_edgesOn _).mpr ⟨ss.trans subset_union_right,edge⟩

theorem domain_union {z : M} (mem : z ∈ S) (hz : Node n z) (U : Finset M)
    (sub : (U : Set M) ⊆ S) :
    Survival.domain dst n z (U ∪ univ.biUnion s) = Survival.domain dst n z U := by
  ext B
  simp only [Survival.domain,mem_filter,h.edges_union U sub,mem_union]
  constructor
  · rintro ⟨old|new,C,m⟩
    · exact ⟨old,C,m⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp new
      exact (h.no_moves mem hz i C m).elim
  · exact fun m => ⟨.inl m.1,m.2⟩

/-- An undefined block can be adjoined to or removed from the input without
affecting the next vertex set. -/
theorem step_union_iff {z : M} (mem : z ∈ S) (hz : Node n z) (U V : Finset M)
    (sub : (U : Set M) ⊆ S) :
    Survival.Step n z (U ∪ univ.biUnion s) V ↔ Survival.Step n z U V := by
  have support (b y) (tr : DefinedTransfer n z b y) :
      Set.range b ⊆ ((↑(U ∪ univ.biUnion s : Finset M)) : Set M) ↔ Set.range b ⊆ (U : Set M) := by
    rw [← Survival.sub_image,← Survival.sub_image]
    have move : Survival.Moves n z (univ.image b) (univ.image y) := ⟨b,y,tr,rfl,rfl⟩
    refine ⟨fun le => ?_,fun le => le.trans subset_union_left⟩
    have dm := (Survival.mem_domain dst).mpr ⟨le,_,move⟩
    rw [h.domain_union mem hz U sub] at dm
    exact ((Survival.mem_domain dst).mp dm).1
  unfold Survival.Step
  refine forall_congr' fun _ => iff_congr Iff.rfl ?_
  exact exists_congr fun b => exists_congr fun y =>
    and_congr_right fun tr => and_congr (support b y tr) Iff.rfl

end Isolated

end VCSimpler.FO.Auxiliary.DisjointBlock
