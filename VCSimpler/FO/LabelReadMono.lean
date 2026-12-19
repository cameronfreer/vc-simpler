module

public import VCSimpler.FO.LabelReadBlock

/-! # Restriction of induced block matches to a smaller tuple and height -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival Unsigned.System Restriction

variable {M N α β : Type} [lang.Structure M] [lang.Structure N]
  {p : ℕ → M} {q : ℕ → N} {i j : ℕ} {a : α → M} {b : α → N}
  {u : β → M} {v : β → N} {A : Laws M} {B : Laws N}
  [DecidableEq M] [DecidableEq N]
  {F : Finset (Run p)} {G : Finset (Run q)}

namespace Match

variable {m : Match p q i a b} {n : Match p q j u v}
  {r : Run p} {z : Run q}

omit [DecidableEq M] [DecidableEq N] in
/-- Compatibility of maps on the smaller carrier suffices to transport
a pair of edges there into the larger diagram. -/
theorem Links.extend {S : Finset M} {T : Finset N} (h : n.Links S T)
    (sub : generated p j u ⊆ generated p i a)
    (old : ∀ (x : generated p j u) (y : generated p i a), x.val = y.val → n.map x = m.map y) :
    m.Links S T := by
  have hit (y : N) (hy : y ∈ T) :
      ∃ x : generated p i a, x.val ∈ S ∧ m.map x = y := by
    have mem : y ∈ Set.range n.map := n.range.symm ▸ h.right hy
    obtain ⟨x,rfl⟩ := mem
    exact ⟨⟨_,sub x.property⟩,(h.mem x).mpr hy,(old _ _ rfl).symm⟩
  refine ⟨h.left.trans sub,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := hit y hy
    exact (m.equiv x).property
  · intro x
    constructor
    · intro hx
      let w : generated p j u := ⟨x.val,h.left hx⟩
      rw [← old w x rfl]
      exact (h.mem w).mp hx
    · intro hx
      obtain ⟨y,hy,e⟩ := hit _ hx
      exact m.diagram_match.1 e ▸ hy

/-- The unmarked diagram records each intermediate transfer, and the
pointing identifies its argument on the true path. -/
theorem Links.step (A : Laws M) (B : Laws N) (hp : MarkedPath p) (hq : MarkedPath q)
    {k : ℕ} (lt : k < i) (h : m.Links (r.edge k) (z.edge k)) :
    m.Links (r.edge (k+1)) (z.edge (k+1)) := by
  obtain ⟨l,y,d,hl,hy⟩ := r.follows k (Nat.zero_le _)
  have sub : Set.range l ⊆ generated p i a := by
    rw [← range_image,hl]
    exact h.left
  let node : generated p i a := ⟨p (k+1),path_mem A hp a lt⟩
  have out := (generated_closed A p i a).transfer (k+1) (Nat.succ_lt_succ lt)
    _ node.property l sub y d.1
  let w : Fin (width (k+1)) → generated p i a := fun x => ⟨l x,sub (Set.mem_range_self x)⟩
  let v : Fin (width (k+1+1)) → generated p i a := fun x => ⟨y x,out (Set.mem_range_self x)⟩
  have tr : DefinedTransfer (k+1) (q (k+1)) (m.map ∘ w) (m.map ∘ v) := by
    rw [← m.path A B hp hq (show k+1 ≤ i from lt)]
    constructor
    · have t := Restriction.transfer_iff (i+1) m.map (k+1) node w v
      rw [← eq_diagram rfl m.diagram_match] at t
      exact (t.mp ((Restriction.transfer_iff _ _ _ _ _ _).mpr ⟨Nat.succ_lt_succ lt,d.1⟩)).2
    · intro eq
      apply d.2
      funext x
      exact congrArg Subtype.val (m.diagram_match.1 (show m.map (v x) = m.map node from
        congrFun eq x))
  have sw : univ.image (m.map ∘ w) = z.edge k := by
    rw [← hl] at h
    exact (m.links_list w).unique h
  have move : Moves (k+1) (q (k+1)) (z.edge k) (univ.image (m.map ∘ v)) :=
    ⟨_,_,tr,sw,rfl⟩
  rw [← hy,← move.unique B (z.follows k (Nat.zero_le _))]
  exact m.links_list v

theorem Links.follow (A : Laws M) (B : Laws N) (hp : MarkedPath p) (hq : MarkedPath q)
    (le : j ≤ i) (h : m.Links (r.edge j) (z.edge j)) :
    m.Links (r.edge i) (z.edge i) := by
  suffices ∀ k, j ≤ k → k ≤ i → m.Links (r.edge k) (z.edge k) from this i le le_rfl
  intro k jk
  induction k,jk using Nat.le_induction with
  | base => exact fun _ => h
  | succ k _ ih =>
    intro lt
    exact (ih (Nat.le_of_succ_le lt)).step A B hp hq lt

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}

/-- Any two enumerations inducing the given compatible diagrams
are ordered by inclusion of their pair relations. -/
theorem Induces.le {e : BlockMatch (system co hp) (system co' hq)}
    (small : n.Induces e) (big : m.Induces d) (le : j ≤ i)
    (sub : Set.range u ⊆ Set.range a)
    (old : ∀ (x : generated p j u) (y : generated p i a), x.val = y.val → n.map x = m.map y) :
    e ≤ d := by
  intro x y h
  obtain ⟨r,z,er,ez,l⟩ := (small x y).mp h
  have l' := l.extend (generated_mono A hp le sub) old
  exact (big x y).mpr ⟨r,z,er,ez,l'.follow A B hp hq le⟩

end Match

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}

/-- Simultaneous restriction in height and tuple. No enumeration of the
small end needs to be chosen before the larger match is given. -/
theorem Allowed.restrict [Finite β] (h : Allowed p q i a b d)
    (s : Suitable A p j u F) (t : Suitable B q j v G)
    (le : j ≤ i) (f : β → α) (ha : ∀ x, a (f x) = u x) (hb : ∀ x, b (f x) = v x) :
    ∃ e : BlockMatch (system co hp) (system co' hq), Allowed p q j u v e ∧
      e.leftBlock = s.endBlock co hp ∧ e.flip.leftBlock = t.endBlock co' hq ∧ e ≤ d := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,old⟩ := m.restrict A B hp hq le f ha hb
  obtain ⟨e,k,l,r⟩ := n.induce s t co co' hp hq
  exact ⟨e,⟨n,k⟩,l,r,k.le hm le (Set.range_subset_iff.mpr fun x => ⟨f x,ha x⟩) old⟩

theorem Allowed.restrict_snoc {n : ℕ} {a : Fin n → M} {b : Fin n → N} {x : M} {y : N}
    (h : Allowed p q i (Fin.snoc a x) (Fin.snoc b y) d)
    (s : Suitable A p j a F) (t : Suitable B q j b G) (le : j ≤ i) :
    ∃ e : BlockMatch (system co hp) (system co' hq), Allowed p q j a b e ∧
      e.leftBlock = s.endBlock co hp ∧ e.flip.leftBlock = t.endBlock co' hq ∧ e ≤ d :=
  h.restrict s t le Fin.castSucc (fun _ => Fin.snoc_castSucc ..) (fun _ => Fin.snoc_castSucc ..)

/-- At a suitable level, a pair can be tested using *any* representatives
whose edges occur inside the diagrams. This also handles repeated points. -/
theorem Match.Induces.links_iff {m : Match p q i a b} (h : m.Induces d)
    (s : Suitable A p i a F) (t : Suitable B q i b G)
    {r : Run p} {z : Run q} (hr : (r.edge i : Set M) ⊆ generated p i a)
    (hz : (z.edge i : Set N) ⊆ generated q i b) :
    d.rel (point A r) (point B z) ↔ m.Links (r.edge i) (z.edge i) := by
  rw [h]
  constructor
  · rintro ⟨u,v,hu,hv,l⟩
    rw [← (s.point_iff l.left hr).mp hu,← (t.point_iff l.right hz).mp hv]
    exact l
  · exact fun l => ⟨r,z,rfl,rfl,l⟩

/-- Characterize the enumeration-free predicate in terms of the two given
families. The block equalities exclude extra pairs outside the families. -/
theorem allowed_iff (s : Suitable A p i a F) (t : Suitable B q i b G) :
    Allowed p q i a b d ↔
      d.leftBlock.val = F.image (point A) ∧ d.flip.leftBlock.val = G.image (point B) ∧
      ∃ m : Match p q i a b, ∀ r ∈ F, ∀ z ∈ G,
        d.rel (point A r) (point B z) ↔ m.Links (r.edge i) (z.edge i) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨h.leftBlock s t,h.rightBlock s t,m,fun _ hr _ hz =>
      h.links_iff s t (s.contains hr) (t.contains hz)⟩
  · rintro ⟨l,r,m,h⟩
    refine ⟨m,fun x y => ?_⟩
    constructor
    · intro xy
      obtain ⟨k,hx,hy⟩ := xy
      have mx : x ∈ d.leftBlock.val := mem_map.mpr ⟨k,mem_univ _,hx⟩
      have my : y ∈ d.flip.leftBlock.val := mem_map.mpr ⟨k,mem_univ _,hy⟩
      rw [l] at mx
      rw [r] at my
      obtain ⟨u,hu,rfl⟩ := mem_image.mp mx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp my
      exact ⟨u,v,rfl,rfl,(h u hu v hv).mp ⟨k,hx,hy⟩⟩
    · rintro ⟨u,v,rfl,rfl,e⟩
      obtain ⟨w,hw,ew⟩ := mem_image.mp (s.point_mem e.left)
      obtain ⟨z,hz,ez⟩ := mem_image.mp (t.point_mem e.right)
      rw [← ew,← ez,h w hw z hz,(s.point_iff (s.contains hw) e.left).mp ew,
        (t.point_iff (t.contains hz) e.right).mp ez]
      exact e

end VCSimpler.FO.Auxiliary.LabelRead
