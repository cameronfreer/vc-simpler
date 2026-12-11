module

public import VCSimpler.ImagePiece

/-! # Exact labeled amalgamation of a span of chart embeddings -/

@[expose] public section

namespace VCSimpler.Chart

variable {A C D X : Type} [DecidableEq A] [Fintype A] [DecidableEq C] [Fintype C]
  [DecidableEq D] [Fintype D] [DecidableEq X] [Fintype X] {ξ : Ordinal.{0}}

/-- A placement of the two children whose intersection is precisely their common root. -/
structure Placement (f : A ↪ C) (g : A ↪ D) (X : Type) [DecidableEq X] [Fintype X] where
  left : C ↪ X
  right : D ↪ X
  left_step : Fintype.card C + 1 = Fintype.card X
  right_step : Fintype.card D + 1 = Fintype.card X
  protectLeft : Prop
  commute : f.trans left = g.trans right
  cover : carrier left ∪ carrier right = Finset.univ
  meet : carrier left ∩ carrier right = carrier (f.trans left)

namespace Placement

variable {f : A ↪ C} {g : A ↪ D} (p : Placement f g X)

theorem agree {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g) :
    (c.piece p.left).AgreeOn (d.piece p.right) (carrier p.left ∩ carrier p.right) := by
  let root := f.trans p.left
  have mapL (S : Finset A) : (S.map f).map p.left = S.map root := Finset.map_map ..
  have mapR (S : Finset A) : (S.map g).map p.right = S.map root := by rw [Finset.map_map, ← p.commute]
  have geomL (S : Finset A) : (c.piece p.left).closed (S.map root) ↔ a.tables.closed S := by
    rw [← mapL,c.piece_closed]; exact (hc.closed S).symm
  have geomR (S : Finset A) : (d.piece p.right).closed (S.map root) ↔ a.tables.closed S := by
    rw [← mapR,d.piece_closed]; exact (hd.closed S).symm
  rw [p.meet]
  refine ⟨(geomL _).mpr a.tables.univ_closed,(geomR _).mpr a.tables.univ_closed,?_,?_,?_⟩
  · intro V hv
    obtain ⟨S,rfl⟩ := Tables.exists_map_of_subset root hv
    exact (geomL S).trans (geomR S).symm
  · intro W B hw hb
    obtain ⟨S,rfl⟩ := Tables.exists_map_of_subset root hw
    obtain ⟨T,rfl⟩ := Tables.exists_map_of_subset root hb
    exact ((mapL S) ▸ (mapL T) ▸ ((c.piece_order p.left (S.map f) (T.map f)).trans (hc.order S T).symm)).trans
      ((mapR S) ▸ (mapR T) ▸ ((hd.order S T).trans (d.piece_order ..).symm))
  · intro B x hb hx
    obtain ⟨S,rfl⟩ := Tables.exists_map_of_subset root hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
    have lv := (c.piece_row p.left _ (Finset.mem_map_of_mem f hz)).trans (hc.row S z hz).symm
    have rv := (d.piece_row p.right _ (Finset.mem_map_of_mem g hz)).trans (hd.row S z hz).symm
    have point : p.right (g z) = root z := congrArg (fun e : A ↪ X => e z) p.commute.symm
    rw [mapL] at lv
    rw [mapR,point] at rv
    exact lv.trans rv.symm

noncomputable def join {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ} (hc : a.Embeds c f) (hd : a.Embeds d g) :
    BinaryJoin X where
  left := c.piece p.left
  right := d.piece p.right
  cover := p.cover
  left_step := by simpa [piece,carrier] using p.left_step
  right_step := by simpa [piece,carrier] using p.right_step
  protectLeft := p.protectLeft
  agree := p.agree hc hd

noncomputable def input {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g) : (p.join hc hd).Input ξ where
  left := c.onImage p.left
  right := d.onImage p.right
  left_tables := rfl
  right_tables := rfl
  agrees {x} hl hr := by
    obtain ⟨z,_,he⟩ := Finset.mem_map.mp (p.meet ▸ Finset.mem_inter.mpr ⟨hl,hr⟩)
    subst x
    have point := congrArg (fun e : A ↪ X => e z) p.commute
    have eq : (⟨(f.trans p.left) z,hr⟩ : carrier p.right) = ontoCarrier p.right (g z) := Subtype.ext point
    exact (c.image_label p.left (f z)).trans ((hc.label z).symm.trans
      ((hd.label z).trans (eq ▸ (d.image_label p.right (g z)).symm)))

theorem embeds_of_exact {Y : Type} [DecidableEq Y] [Fintype Y] (c : Chart Y ξ) (e : Y ↪ X)
    (G : Chart X ξ) (h : BinaryJoin.Input.ExactOn G (c.piece e) (c.onImage e).label) :
    c.Embeds G e where
  closed S := ((c.piece_closed e S).symm).trans ((h.closed (Finset.map_subset_map.mpr (Finset.subset_univ S))).symm)
  order S T := ((c.piece_order e S T).symm).trans ((h.thin (Finset.map_subset_map.mpr (Finset.subset_univ S))
    (Finset.map_subset_map.mpr (Finset.subset_univ T))).symm)
  row S x hx := ((c.piece_row e S hx).symm).trans ((h.row (Finset.map_subset_map.mpr (Finset.subset_univ S))
    (e x) (Finset.mem_map_of_mem e hx)).symm)
  label x := ((c.image_label e x).symm).trans (h.labels (ontoCarrier e x)).symm

theorem amalgamate {a : Chart A ξ} {c : Chart C ξ} {d : Chart D ξ}
    (hc : a.Embeds c f) (hd : a.Embeds d g) :
    ∃ G : Chart X ξ, c.Embeds G p.left ∧ d.Embeds G p.right :=
  ⟨(p.input hc hd).amalgam, embeds_of_exact _ _ _ (p.input hc hd).exact_left,
    embeds_of_exact _ _ _ (p.input hc hd).exact_right⟩

end Placement
end VCSimpler.Chart
