module

public import VCSimpler.FO.LabelReadTable

/-! # The block match induced on the two survivor systems -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Survival Unsigned.System Restriction

variable {M N α β : Type} [lang.Structure M] [lang.Structure N]
  {p : ℕ → M} {q : ℕ → N} {i j : ℕ} {a : α → M} {b : α → N}
  {u : β → M} {v : β → N} {A : Laws M} {B : Laws N}
  [DecidableEq M] [DecidableEq N]
  {F : Finset (Run p)} {G : Finset (Run q)}

variable [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {d : BlockMatch (system co hp) (system co' hq)}

/-- Enumerate the local chart by its actual representatives in the suitable end. -/
theorem Suitable.chart (s : Suitable A p i a F) (co : A.order.Cofinal) (hp : MarkedPath p)
    (D : DecodedBlock A.toLocalLaws (i+1) (supportAt F i)) :
    ∃ (e : Fin D.k ↪ Point A p) (r : Fin D.k → Run p),
      Unsigned.enumerate (system co hp).data e = D.p ∧
      (∀ x, point A (r x) = e x) ∧ (∀ x, r x ∈ F) ∧
      ∀ x, (r x).edge i = (D.edge x).val := by
  choose r hr he using fun x => (s.edge_iff _).mp (D.edge x).property
  have inj : Function.Injective (fun x => point A (r x)) := by
    intro x y h
    have eq := (s.point_iff (s.contains (hr x)) (s.contains (hr y))).mp h
    rw [he,he] at eq
    exact D.edge.injective (Subtype.ext eq)
  let e : Fin D.k ↪ Point A p := ⟨_,inj⟩
  have ch : Survival.Chart e D.p := ⟨D.admissible,r,fun _ => rfl,i,s.tail.reads (d := D) r he⟩
  exact ⟨e,r,system_reads co hp ch,fun _ => rfl,hr,he⟩

/-- The induced pairs form a block match. The local enumeration disappears
from the statement, including when the two blocks are empty. -/
theorem Match.exists_induced (m : Match p q i a b)
    (s : Suitable A p i a F) (t : Suitable B q i b G)
    (co : A.order.Cofinal) (co' : B.order.Cofinal) (hp : MarkedPath p) (hq : MarkedPath q) :
    ∃ d : BlockMatch (system co hp) (system co' hq), m.Induces d := by
  let D : DecodedBlock A.toLocalLaws (i+1) (supportAt F i) := s.tail.decode i le_rfl
  let E : DecodedBlock B.toLocalLaws (i+1) (supportAt G i) := t.tail.decode i le_rfl
  obtain ⟨e,_,links⟩ := m.table s t D E
  obtain ⟨L,r,hL,pr,hr,er⟩ := s.chart co hp D
  obtain ⟨R,z,hR,pz,hz,ez⟩ := t.chart co' hq E
  let W := e.toEmbedding.trans R
  have hw : Unsigned.enumerate (system co' hq).data W = D.p := by
    unfold W
    rw [(system co' hq).nested e.toEmbedding R,hR]
    exact e.eq_pullback.symm
  have closed : (system co hp).data.part (univ.map L) := by
    change (Unsigned.enumerate (system co hp).data L).part univ
    rw [hL]
    exact D.admissible.laws.whole
  have same := hw.trans hL.symm
  let d : BlockMatch (system co hp) (system co' hq) :=
    ⟨D.k,L,W,closed,fun S => iff_of_eq (congrArg (fun P => P.part S) same.symm),
      fun S => congrArg (fun P => P.grade S) same,
      fun S x => congrArg (fun P => P.row S x) same⟩
  refine ⟨d,fun x y => ?_⟩
  constructor
  · rintro ⟨j,rfl,rfl⟩
    refine ⟨r j,z (e j),pr j,pz _,?_⟩
    rw [er,ez]
    exact links j
  · rintro ⟨u,v,rfl,rfl,h⟩
    have hu := run_mem_edges A u i (U := supportAt F i)
      (fun x hx => (s.support_iff x).mpr ⟨h.left hx,run_vertex A u i hx⟩)
    obtain ⟨j,hj⟩ := D.edge.surjective ⟨_,hu⟩
    have eq : (D.edge j).val = u.edge i := congrArg Subtype.val hj
    have l := links j
    rw [eq] at l
    refine ⟨j,(pr j).symm.trans ?_,(pz (e j)).symm.trans ?_⟩
    · exact (s.point_iff (s.contains (hr j)) h.left).mpr ((er j).trans eq)
    · exact (t.point_iff (t.contains (hz _)) h.right).mpr ((ez _).trans (l.unique h))

theorem Match.induce [Finite α] (m : Match p q i a b)
    (s : Suitable A p i a F) (t : Suitable B q i b G)
    (co : A.order.Cofinal) (co' : B.order.Cofinal) (hp : MarkedPath p) (hq : MarkedPath q) :
    ∃ d : BlockMatch (system co hp) (system co' hq), m.Induces d ∧
      d.leftBlock = s.endBlock co hp ∧ d.flip.leftBlock = t.endBlock co' hq := by
  obtain ⟨d,h⟩ := m.exists_induced s t co co' hp hq
  exact ⟨d,h,Subtype.ext (h.leftBlock s t),Subtype.ext (h.rightBlock s t)⟩

theorem Match.exists_allowed [Finite α] (m : Match p q i a b)
    (s : Suitable A p i a F) (t : Suitable B q i b G)
    (co : A.order.Cofinal) (co' : B.order.Cofinal) (hp : MarkedPath p) (hq : MarkedPath q) :
    ∃ d : BlockMatch (system co hp) (system co' hq), Allowed p q i a b d ∧
      d.leftBlock = s.endBlock co hp ∧ d.flip.leftBlock = t.endBlock co' hq := by
  obtain ⟨d,h⟩ := m.exists_induced s t co co' hp hq
  have ok : Allowed p q i a b d := ⟨m,h⟩
  exact ⟨d,ok,ok.leftBlock s t,ok.rightBlock s t⟩

end VCSimpler.FO.Auxiliary.LabelRead
