module

public import VCSimpler.AttachmentOrder

/-! # Rigidity of complete towers at uncountable stages -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower.History

open Chart Coding Reading Set FirstOrder

variable {need : Prop} {w : Height} {X : Type} [Infinite X] {K : ℕ∞} {e : Index ≃ X} {H : History w e K}

/-- A stamp missing from the initial segment forces the other endpoint of
a named pair to occur strictly later. -/
private theorem late_pair (U : Complete H.family need) (big : first ≤ w.ξ) (x : X) (b : Index) :
    ∃ j : Index, b < j ∧ ∃ P : BaseChart 2, @Names X U.structureOn 2 P ![x, e j] := by
  let stamp (i : Index) : Stamp := some (i.val, 1)
  have inj : Function.Injective stamp := fun _ _ h =>
    Subtype.ext (congrArg Prod.fst (Option.some.inj h))
  have small : (Iic b).Countable := by
    rw [← insert_Iio]
    exact (countable_Iio_index b).insert _
  obtain ⟨β, hβ⟩ := bounded_countable _ ((small.image (U.label ∘ e)).preimage inj)
  have missing : stamp β ∉ (U.label ∘ e) '' Iic b := fun h => (lt_irrefl β) (hβ β h)
  let := U.structureOn
  obtain ⟨A, occ⟩ := singleton_occurs U.lawful x
  let D := Uniform.departing (Fin 1) 1 (lt_of_lt_of_le β.property big)
  obtain ⟨P, s⟩ := strip (Generic.empty_embeds A (emptyMap 1))
    (Generic.empty_embeds D (Fin.castAddEmb 1)) False
  have zero : D.topGrade = 0 := D.tables.grade_eq_zero_iff.mpr (by
    ext; simp [D, Uniform.departing, finalTop])
  have grade : P.topGrade = A.topGrade := by
    simpa only [atGrade_self, zero, Nat.max_zero] using s.grade w.ξ
  have bound : P.topGrade ≤ K := by rw [grade]; exact U.bound occ
  obtain ⟨ys, named, labels⟩ := U.one _ _ P s.left
    (fun _ => s.left_min (.inl ((fixed_empty_iff D _).mpr zero))) bound _ occ
  have lab : U.label (ys 0) = stamp β := (labels 1).trans (s.right.label 0).symm
  obtain ⟨j, hj⟩ := e.surjective (ys 0)
  have late : b < j := lt_of_not_ge fun h => missing ⟨j, h, (congrArg U.label hj).trans lab⟩
  have tuple : Fin.append (fun _ : Fin 1 => x) ys = ![x, e j] := by
    funext i
    fin_cases i
    · rfl
    exact hj.symm
  exact ⟨j, late, P.base, tuple ▸ named⟩

/-- At the step adding the common endpoint, the traces of both pairs are
closed through a removable point, hence comparable. -/
theorem pair_unique (U : Complete H.family need) {j : Index} {x y : X}
    (hx : e.symm x < j) (hy : e.symm y < j) {P Q : BaseChart 2}
    (p : @Names X U.structureOn 2 P ![x, e j])
    (q : @Names X U.structureOn 2 Q ![y, e j]) : x = y := by
  obtain ⟨R, hr, rx, rj⟩ := H.pair hx.le
  obtain ⟨T, ht, ty, _⟩ := H.pair hy.le
  rw [e.apply_symm_apply] at rx ty
  obtain ⟨B, hb, rb, tb⟩ := (H.step j).good.dir _ hr _ ht
  rcases (H.step j).form B hb with old | ⟨A, _, E, rfl⟩
  · exact (H.fresh j _ old (Node.range_le rb rj)).elim
  have he : E.node ∈ H.family := mem_iUnion.mpr ⟨j, hb⟩
  obtain ⟨i, hi⟩ := E.last
  have cp := U.trace he p
  have cq := U.trace he q
  rw [Matrix.range_cons_cons_empty] at cp cq
  have eq {u v : X} (lt : e.symm u < j) (mem : u ∈ range E.node.pt)
      (sub : indices E.node.pt {u, e j} ⊆ indices E.node.pt {v, e j}) : u = v := by
    obtain ⟨k, rfl⟩ := mem
    have h := mem_indices.mp (sub (mem_indices.mpr (mem_insert _ _)))
    exact (mem_insert_iff.mp h).resolve_right fun h =>
      lt.ne (e.symm_apply_eq.mpr (mem_singleton_iff.mp h))
  exact (extreme_chain _ _ (E.extreme hi) cp cq (by simp [hi]) (by simp [hi])).elim
    (eq hx (Node.range_le rb rx)) (fun h => (eq hy (Node.range_le tb ty) h).symm)

/-- Every automorphism of a complete tower at an uncountable stage fixes every point. -/
theorem rigid (U : Complete H.family need) (big : first ≤ w.ξ)
    (f : @FirstOrder.Language.Equiv chartLanguage X X U.structureOn U.structureOn)
    (x : X) : f x = x := by
  obtain ⟨a, fixed⟩ := tail_fixed U U f
  obtain ⟨j, late, P, named⟩ := late_pair U big x (max a (max (e.symm x) (e.symm (f x))))
  obtain ⟨aj, rest⟩ := max_lt_iff.mp late
  obtain ⟨xj, fxj⟩ := max_lt_iff.mp rest
  have mapped : @Names X U.structureOn 2 P (f ∘ ![x, e j]) :=
    (@Language.Equiv.map_rel chartLanguage X X U.structureOn U.structureOn f _ P _).mpr named
  have tuple : f ∘ ![x, e j] = ![f x, e j] := by
    funext i
    fin_cases i
    · rfl
    exact fixed j aj.le
  rw [tuple] at mapped
  exact pair_unique U fxj xj mapped named

end VCSimpler.UncountableModel.Tower.History
