module

public import VCSimpler.FO.Height

/-! # A legal successor receives once one point resolves at unbounded grade. -/

public section

namespace VCSimpler.FO.Intrinsic.System

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X : Type} [DecidableEq X] {M : System X} {ξ : Ordinal.{0}} {l s : X → Stamp}

theorem Receiver.advance (rec : M.Receiver ξ l)
    (high : ∀ k : ℕ, ∃ n, ∃ (b : Block n ξ) (f : Fin n ↪ X), M.Displays l b f ∧ k < b.topGrade)
    (law : M.Legal (Order.succ ξ) s) (proj : ∀ x, (s x).project ξ = l x)
    {x : X} (top : l x = none) (resolves : (s x).offset ξ ≠ ⊤) :
    M.Receiver (Order.succ ξ) s := by
  have le := Order.le_succ ξ
  have labels : (fun x => (s x).project ξ) = l := funext proj
  subst l
  refine ⟨law,?_⟩
  intro n m a d f i root ok fits minimal
  obtain ⟨k,e,eq⟩ := enumerate_node i
  have front : i.trans e.symm.toEmbedding = Fin.castAddEmb k :=
    Function.Embedding.ext fun j => e.symm_apply_eq.mpr (eq j).symm
  have back := d.reindex_embeds e
  have hd := fits.comp (back.inverse e)
  rw [front] at hd
  let D := d.reindex e
  have fixed : D.Fixed (Fin.castAddEmb k) := by
    suffices h : d.Fixed ((Fin.castAddEmb k).trans e.toEmbedding) from (back.fixed_comp.mp h).2
    rw [show (Fin.castAddEmb k).trans e.toEmbedding = i from Function.Embedding.ext eq]
    exact minimal
  suffices hit : ∃ g, M.Displays s D g ∧ (Fin.castAddEmb k).trans g = f by
    obtain ⟨g,o,r⟩ := hit
    refine ⟨_,o.restrict (back.inverse e),?_⟩
    change (i.trans e.symm.toEmbedding).trans g = f
    rw [front,r]
  by_cases hk : k = 0
  · subst k
    exact ⟨_,root.restrict (hd.inverse (Equiv.refl _)),rfl⟩
  obtain ⟨_,b,v,hb,big⟩ := high (max (D.atGrade ξ) (max ((s x).offset ξ).toNat
    (Finset.univ.sup fun j => ((D.label j).offset ξ).toNat)))
  obtain ⟨t,c,g,o,sub⟩ := law.cover (insert x (carrier f ∪ carrier v))
  obtain ⟨z,_,hz⟩ := Finset.mem_map.mp (sub (Finset.mem_insert_self ..))
  have both := (Finset.insert_subset_iff.mp sub).2
  obtain ⟨j,hc,rfl⟩ := root.nested o (Finset.subset_union_left.trans both)
  obtain ⟨_,emb,_⟩ := hb.nested (o.project le) (Finset.subset_union_right.trans both)
  have bound : b.topGrade ≤ c.atGrade ξ := by
    have h := emb.atGrade_le ξ
    rw [atGrade_self,atGrade_self] at h
    unfold topGrade at h
    rw [c.top_after_projection] at h
    exact h
  obtain ⟨full,low,above⟩ := (max_lt_iff.mp (big.trans_le bound)).imp_right max_lt_iff.mp
  have present : z ∈ startingMask c.label ξ := by
    rw [mem_startingMask,← Stamp.project_eq_none,← o.2,hz]
    exact top
  have small : (c.label z).offset ξ < c.atGrade ξ := by
    rw [← o.2,hz,← ENat.natCast_toNat resolves]
    exact ENat.natCast_lt_natCast.mpr low
  have nt : n < t := by
    have h : n ≤ t := by simpa using Fintype.card_le_of_embedding j
    apply h.lt_of_ne
    rintro rfl
    let u := Equiv.ofBijective j (Finite.injective_iff_bijective.mp j.injective)
    exact full.not_ge ((hc.inverse u).atGrade_le ξ |>.trans (hd.atGrade_le ξ))
  let p := FO.placement j k False
  obtain ⟨_,G,u,adm,hl,hr,grade,_⟩ := amalgamate p (by omega) (by omega)
    (M.admitted o.1) (hereditary ok (emb_project back bot_le)) hc hd
  have cap := (grade ξ le).trans (max_eq_left full.le)
  have force : (G.project ξ le).Fixed (p.left.trans u) := by
    unfold Fixed
    rw [G.top_after_projection]
    exact hl.minimal_start_of_low cap present small
  obtain ⟨w,named,r⟩ := rec.receive (o.project le)
    (by rw [zero,Chart.project_project]; exact adm) (emb_project hl le) force
  have agree : j.trans (p.left.trans u) = (Fin.castAddEmb k).trans (p.right.trans u) :=
    Function.Embedding.ext fun i => congrArg u (congrArg (fun h => h i) p.commute)
  have donor : D.Embeds (law.chart named.1) (p.right.trans u) := by
    refine (FO.recover (E := law.chart named.1) hl hr cap present small rfl (fun i => named.2 i) ?_ ?_ fixed full.le ?_).2
    · intro i
      change s (((p.left.trans u).trans w) i) = _
      rw [r,o.2,hl.label]
    · unfold carrier
      rw [Finset.map_map,← agree,← Finset.map_map]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · intro i _ finite
      rw [← ENat.natCast_toNat finite]
      exact ENat.natCast_lt_natCast.mpr ((Finset.le_sup
        (f := fun j => ((D.label j).offset ξ).toNat) (Finset.mem_univ i)).trans_lt above)
  refine ⟨_,(law.shows named.1).restrict donor,?_⟩
  change ((Fin.castAddEmb k).trans (p.right.trans u)).trans w = _
  rw [← agree]
  exact congrArg (fun h => j.trans h) r

end VCSimpler.FO.Intrinsic.System
