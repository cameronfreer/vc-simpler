module

public import VCSimpler.IndexedJoin

/-! # The full-grade side of a projected amalgam -/

@[expose] public section

namespace VCSimpler.Chart

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

theorem Embeds.grade_map {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) (S : Finset C) : c.tables.grade S = d.tables.grade (S.map e) := by
  unfold Tables.grade
  rw [Finset.sup_map]
  exact Finset.sup_congr rfl (fun x hx => h.row S x hx)

theorem Embeds.trace_start {c : Chart C ξ} {d : Chart X ξ} {e : C ↪ X}
    (h : c.Embeds d e) (β) :
    startingMask d.label β ∩ carrier e = (startingMask c.label β).map e := by
  ext x
  simp only [carrier,Finset.mem_inter,Finset.mem_map,Finset.mem_univ,true_and,mem_startingMask]
  constructor
  · rintro ⟨hx,i,rfl⟩; exact ⟨i,h.label i ▸ hx,rfl⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨h.label i ▸ hi,i,rfl⟩

omit [Fintype X] in
theorem piece_grade_trace (c : Chart C ξ) (e : C ↪ X) {S B}
    (hs : B ∩ carrier e = S.map e) : (c.piece e).grade B = c.tables.grade S := by
  have inside : S.map e ⊆ carrier e := Finset.map_subset_map.mpr (Finset.subset_univ S)
  have hc : (c.piece e).cut B = (c.piece e).cut (S.map e) :=
    (Piece.cut_eq_iff _).mpr (hs.trans (Finset.inter_eq_left.mpr inside).symm)
  unfold Piece.grade
  rw [hc,c.cut_map]
  exact ((c.image_embeds e).grade_map S).symm

namespace Placement

variable {f : A ↪ C} {g : A ↪ D} (p : Placement f g X)
  {a : Chart A (Order.succ ξ)} {c : Chart C (Order.succ ξ)} {d : Chart D (Order.succ ξ)}
  (hc : a.Embeds c f) (hd : a.Embeds d g)

theorem grade_start (β : Ordinal.{0}) :
    (p.input hc hd).amalgam.tables.grade (startingMask (p.input hc hd).amalgam.label β) =
      max (c.tables.grade (startingMask c.label β)) (d.tables.grade (startingMask d.label β)) := by
  let u := p.input hc hd
  have hl := embeds_of_exact _ _ _ u.exact_left
  have hr := embeds_of_exact _ _ _ u.exact_right
  change u.labelData.system.grade (startingMask u.amalgam.label β) = _
  rw [BinaryJoin.tables_grade]
  exact congrArg₂ max (c.piece_grade_trace p.left (hl.trace_start β)) (d.piece_grade_trace p.right (hr.trace_start β))

theorem minimal_start_of_low
    (full : d.tables.grade (startingMask d.label ξ) ≤ c.tables.grade (startingMask c.label ξ))
    {x : C} (present : x ∈ startingMask c.label ξ)
    (low : (c.label x).offset ξ < c.tables.grade (startingMask c.label ξ)) :
    (p.input hc hd).amalgam.tables.MinimalOver (startingMask (p.input hc hd).amalgam.label ξ) (carrier p.left) := by
  let u := p.input hc hd
  let G := u.amalgam
  let B := startingMask G.label ξ
  have hl : c.Embeds G p.left := embeds_of_exact _ _ _ u.exact_left
  have grade : G.tables.grade B = c.tables.grade (startingMask c.label ξ) :=
    (p.grade_start hc hd ξ).trans (max_eq_left full)
  have trace := hl.trace_start ξ
  have gx : p.left x ∈ B ∩ carrier p.left := trace ▸ Finset.mem_map_of_mem _ present
  have lx : (G.label (p.left x)).offset ξ < G.tables.grade B := by rw [← hl.label,grade]; exact low
  have row := G.tables.low_forces_row (G.blocks ξ (Order.lt_succ ξ)) (Finset.mem_inter.mp gx).1 lx
  by_contra hn
  have ef : G.tables.grade (B ∩ carrier p.left) = G.tables.grade B := by
    rw [trace,← hl.grade_map,grade]
  have eq := G.legal.nonminimal ((hl.closed _).mp c.tables.univ_closed) hn ef _ gx
  exact lx.ne ((min_eq_left lx.le).symm.trans ((row _ (Finset.mem_inter.mp gx).1).trans (congrArg Nat.cast eq)))

end Placement
end VCSimpler.Chart
