module

public import VCSimpler.LabelSupports
public import VCSimpler.UnionProfiles

/-! # Installing the actual low blocks and the default rows -/

@[expose] public section

namespace VCSimpler.BinaryJoin

variable {splitParts : Prop} [policy : PartPolicy splitParts]

variable {X : Type} [DecidableEq X] [Fintype X] (J : BinaryJoin X)

structure LabelData (ξ : Ordinal.{0}) where
  label : X → Stamp
  visible (x : X) : (label x).project ξ = label x
  left_block (β) : β < ξ → J.left.lawful (startingMask label β) (fun x => (label x).offset β)
  right_block (β) : β < ξ → J.right.lawful (startingMask label β) (fun x => (label x).offset β)

namespace LabelData

variable {J} {ξ : Ordinal.{0}} (d : J.LabelData ξ)

def Active (B : Finset X) := ∃ β < ξ, LowStart d.label J.height B β

noncomputable def cap (B : Finset X) (β : Ordinal.{0}) (x : X) :=
  min ((d.label x).offset β) (J.height B : ℕ∞)

theorem cap_compatible {B β} (hb : β < ξ) (start : B = startingMask d.label β) :
    J.left.Compatible J.right B (d.cap B β) := by
  subst B
  exact ⟨Tables.lawful_cap J.left.legal (d.left_block β hb) (le_max_left ..),
    Tables.lawful_cap J.right.legal (d.right_block β hb) (le_max_right ..),fun _ _ => min_le_right ..⟩

noncomputable def offset (B : Finset X) : X → ℕ∞ := by
  classical
  exact if h : d.Active B then d.cap B h.choose else (Piece.default_rows J.agree B).choose

theorem offset_active {B β} (hb : β < ξ) (low : LowStart d.label J.height B β) :
    d.offset B = d.cap B β := by
  classical
  have h : d.Active B := ⟨β,hb,low⟩
  simp only [offset,dite_eq_left h,h.choose_spec.2.unique low]

theorem offset_default {B} (h : ¬ d.Active B) :
    d.offset B = (Piece.default_rows J.agree B).choose := by classical simp [offset,h]

theorem compatible (B) : J.left.Compatible J.right B (d.offset B) := by
  by_cases active : d.Active B
  · obtain ⟨β,hβ,low⟩ := active
    rw [d.offset_active hβ low]
    exact d.cap_compatible hβ low.1
  · rw [d.offset_default active]
    exact (Piece.default_rows J.agree B).choose_spec.1

theorem inherited {C D : Piece X} (agree : C.AgreeOn D (C.points ∩ D.points))
    (cover : ∀ x, x ∈ C.points ∨ x ∈ D.points)
    (height : ∀ B, J.height B = max (C.grade B) (D.grade B))
    (compat : ∀ B, C.Compatible D B (d.offset B)) {B}
    (hm : D.minimal B (C.points ∩ D.points))
    (fallback : C.CopiesRow B (Piece.default_rows J.agree B).choose) :
    C.CopiesRow B (d.offset B) := by
  by_cases active : d.Active B
  · obtain ⟨β,hβ,low⟩ := active
    obtain ⟨x,hx,hl⟩ := low.2
    have hlo : d.offset B x < max (C.grade B) (D.grade B) := by
      rw [d.offset_active hβ low, ← height]
      exact (min_le_left ..).trans_lt hl
    apply Piece.inherited_of_low agree (compat B) hm
    exact (cover x).imp (fun hs => ⟨x,hx,hs,hlo⟩) (fun hs => ⟨x,hx,hs,hlo⟩)
  · rwa [d.offset_default active]

noncomputable def installed : J.Installed where
  offset := d.offset
  compatible := d.compatible
  left_inherits {B} hm := d.inherited J.agree J.mem_side (fun _ => rfl) d.compatible hm
    ((Piece.default_rows J.agree B).choose_spec.2.1 hm)
  right_inherits {B} hm := d.inherited (C := J.right) (D := J.left)
    (by rw [Finset.inter_comm]; exact J.agree.symm) (fun x => (J.mem_side x).symm)
    (fun _ => max_comm ..) (fun B => (d.compatible B).symm)
    (by rwa [Finset.inter_comm]) ((Piece.default_rows J.agree B).choose_spec.2.2.1 hm)

theorem uniform_inactive {B} (hn : ¬ d.Active B)
    (hl : ¬ J.left.minimal B J.overlap) (hr : ¬ J.right.minimal B J.overlap) :
    d.installed.uniform B := by
  intro x _
  change d.offset B x = _
  rw [d.offset_default hn]
  exact (Piece.default_rows J.agree B).choose_spec.2.2.2 hr hl x

theorem inactive_top : ¬ d.Active (finalTop d.label) := by
  rintro ⟨β,_,_,x,hx,hl⟩
  rw [mem_finalTop.mp hx] at hl
  exact not_top_lt hl

end LabelData
end VCSimpler.BinaryJoin
