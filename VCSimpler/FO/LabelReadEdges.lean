module

public import VCSimpler.FO.LabelReadPairs

/-! # Recovering the top edges and both survivor blocks from a diagram match -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival Unsigned.System Restriction

variable {M N α β : Type} [lang.Structure M] [lang.Structure N]
  {p : ℕ → M} {q : ℕ → N} {i j : ℕ} {a : α → M} {b : α → N}
  {u : β → M} {v : β → N} {A : Laws M} {B : Laws N}
  [DecidableEq M] [DecidableEq N]
  {F : Finset (Run p)} {G : Finset (Run q)}

namespace Match

variable (m : Match p q i a b)

section Rows
omit [DecidableEq M] [DecidableEq N]

theorem vertex (x : generated p i a) (h : Vertex i x.val) : Vertex i (m.map x) := by
  have t := vertex_iff (i+1) m.map i x
  rw [← eq_diagram rfl m.diagram_match] at t
  exact (t.mp ((vertex_iff _ _ _ _).mpr ⟨Nat.lt_succ_self _,h⟩)).2

theorem value (A : Laws M) (B : Laws N) {k : ℕ} (hk : k ≤ i+1) :
    ∃ x : generated p i a, x.val = A.order.value k ∧ m.map x = B.order.value k := by
  let x : generated p i a := ⟨_,(generated_closed A p i a).threshold k hk _
    (A.order.threshold_value k)⟩
  have t := threshold_iff (i+1) m.map k x
  rw [← eq_diagram rfl m.diagram_match] at t
  exact ⟨x,rfl,(B.order.threshold_iff _ _).mp (t.mp
    ((threshold_iff _ _ _ _).mpr ⟨hk,A.order.threshold_value k⟩)).2⟩

/-- A true row uses named thresholds within the stock of the diagram. -/
theorem row (A : Laws M) (B : Laws N)
    (w : Fin (i+1) → Fin (width (i+1)) → generated p i a) {g r : ℕ}
    (h : Row (i+1) (fun j => Subtype.val ∘ w j) (A.order.value g) (A.order.value r)) :
    Row (i+1) (fun j => m.map ∘ w j) (B.order.value g) (B.order.value r) := by
  have bound {k : ℕ} (ht : ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ Threshold j (A.order.value k)) :
      k ≤ i+1 := by
    obtain ⟨j,_,le,hj⟩ := ht
    exact (A.order.value_injective ((A.order.threshold_iff j _).mp hj)).le.trans le
  have typed := A.typing _ _ _ _ h
  obtain ⟨x,hx,ex⟩ := m.value A B (bound typed.grade)
  obtain ⟨y,hy,ey⟩ := m.value A B (bound typed.entry)
  have t := Restriction.row_iff (i+1) m.map (i+1) w x y
  rw [← eq_diagram rfl m.diagram_match] at t
  rw [← ex,← ey]
  rw [← hx,← hy] at h
  exact (t.mp ((Restriction.row_iff _ _ _ _ _ _).mpr ⟨le_rfl,h⟩)).2

end Rows

theorem edge (s : Suitable A p i a F) (t : Suitable B q i b G) {S : Finset M}
    (h : S ∈ edgesOn A.toLocalLaws (i+1) (supportAt F i)) :
    ∃ T ∈ edgesOn B.toLocalLaws (i+1) (supportAt G i), m.Links S T := by
  obtain ⟨sub,l,hl,rfl⟩ := (mem_edgesOn _).mp h
  have mem (k) := (s.support_iff _).mp (sub (mem_image_of_mem l (mem_univ k)))
  let w : Fin (width (i+1)) → generated p i a := fun k => ⟨l k,(mem k).1⟩
  refine ⟨_,(mem_edgesOn _).mpr ⟨?_,m.map ∘ w,?_,rfl⟩,m.links_list w⟩
  · intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact (t.support_iff _).mpr ⟨(m.equiv (w k)).property,m.vertex _ (mem k).2⟩
  · exact m.row A B (fun _ => w) (g := 1) (r := 1) hl

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}

theorem Induces.leftBlock {m : Match p q i a b} (h : m.Induces d)
    (s : Suitable A p i a F) (t : Suitable B q i b G) :
    d.leftBlock.val = F.image (point A) := by
  ext x
  change x ∈ univ.map d.left ↔ _
  constructor
  · intro hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    obtain ⟨r,_,e,_,l⟩ := (h _ _).mp (show d.rel (d.left k) (d.right k) from ⟨k,rfl,rfl⟩)
    exact (s.mem_iff _).mpr ⟨r,e,l.left⟩
  · intro hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨T,hT,l⟩ := m.edge s t ((s.edge_iff _).mpr ⟨r,hr,rfl⟩)
    obtain ⟨z,_,rfl⟩ := (t.edge_iff _).mp hT
    obtain ⟨k,hk,_⟩ := (h (point A r) (point B z)).mpr ⟨r,z,rfl,rfl,l⟩
    exact mem_map.mpr ⟨k,mem_univ _,hk⟩

theorem Induces.rightBlock {m : Match p q i a b} (h : m.Induces d)
    (s : Suitable A p i a F) (t : Suitable B q i b G) :
    d.flip.leftBlock.val = G.image (point B) :=
  h.flip.leftBlock t s

end Match

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}

theorem Allowed.leftBlock [Finite α] (h : Allowed p q i a b d)
    (s : Suitable A p i a F) (t : Suitable B q i b G) :
    d.leftBlock = s.endBlock co hp := by
  obtain ⟨_,hm⟩ := h
  exact Subtype.ext (hm.leftBlock s t)

theorem Allowed.rightBlock [Finite α] (h : Allowed p q i a b d)
    (s : Suitable A p i a F) (t : Suitable B q i b G) :
    d.flip.leftBlock = t.endBlock co' hq :=
  h.flip.leftBlock t s

end VCSimpler.FO.Auxiliary.LabelRead
