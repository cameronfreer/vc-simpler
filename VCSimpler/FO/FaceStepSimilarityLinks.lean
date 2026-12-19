module

public import VCSimpler.FO.FaceStepSimilarityPieces

/-! # Composition and projection of links through common nodes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Construction Restriction

variable {A B M : Type} [lang.Structure A] [lang.Structure B] {k i : ℕ}
  {f : A → M} {g : B → M} {x y z u v w t p q : M}

namespace SimGlue

open Construction.NodeGlue (together together_symm)

variable [lang.Structure M] (P : Setup k f g)
include P

theorem high_symm (a : High f g i t x y) :
    High f g i t y x := by
  rcases a with e|⟨u,r,h⟩
  · exact .inl e.symm
  · exact .inr ⟨u,old_symm P r,h⟩

theorem link_symm (a : Link f g i t x y) :
    Link f g i t y x := by
  rcases a with a|⟨c,l,r,b,d⟩
  · exact .inl (high_symm P a)
  · exact .inr ⟨c,l,r,high_symm P d,high_symm P b⟩

/-- Lowering the cutoff preserves both steps of a link. -/
theorem link_down (a : Link f g i t x y) (lt : Below u t) : Link f g i u x y := by
  have down {x y} (b : High f g i t x y) : High f g i u x y := by
    rcases b with eq|⟨v,r,nv⟩
    · exact .inl eq
    · exact .inr ⟨v,r,fun e => nv ((less P _ _).mpr
        (P.order.trans _ _ _ ((less P _ _).mp e) lt))⟩
  rcases a with b | ⟨c,l,r,b,d⟩
  · exact .inl (down b)
  · exact .inr ⟨c,l,r,down b,down d⟩

/-- If the endpoints share a piece, so does the whole triangle. -/
theorem contract (xy : High f g i t x y) (yz : High f g i t y z)
    (side : Together f g x z) : High f g i t x z := by
  rcases xy with rfl|⟨u,a,hu⟩
  · exact yz
  rcases yz with rfl|⟨v,b,hv⟩
  · exact .inr ⟨u,a,hu⟩
  by_cases ne : x = z
  · exact .inl ne
  obtain ⟨w,c,_⟩ := old_exists P (old_typed P a).1 (old_typed P b).2.1 ne side
  refine .inr ⟨w,c,fun bad => ?_⟩
  rw [less P] at hu hv bad
  have gt {v : M} (h : InOrder v) (e : ¬ Below v t) : Below w v := by
    rcases P.order.linear t v (P.order.typed _ _ bad).2 h with rfl|lt|lt
    · exact bad
    · exact P.order.trans _ _ _ bad lt
    · exact (e lt).elim
  exact old_ultra P a b c ⟨gt (old_order P a) hu,gt (old_order P b) hv⟩

theorem collapse (a : Link f g i t x y) (side : Together f g x y) :
    High f g i t x y := by
  rcases a with a|⟨_,_,_,b,c⟩
  · exact a
  · exact contract P b c side

theorem join (xy : High f g i t x y) (yz : High f g i t y z) :
    Link f g i t x z := by
  by_cases side : Together f g x z
  · exact .inl (contract P xy yz side)
  rcases xy with rfl|⟨u,a,hu⟩
  · exact .inl yz
  rcases yz with rfl|⟨v,b,hv⟩
  · exact .inl (.inr ⟨_,a,hu⟩)
  have common : y ∈ Set.range f ∧ y ∈ Set.range g := by
    rcases together a with ⟨l,m⟩|⟨l,m⟩ <;> rcases together b with ⟨p,q⟩|⟨p,q⟩
    · exact (side (.inl ⟨l,q⟩)).elim
    · exact ⟨m,p⟩
    · exact ⟨p,m⟩
    · exact (side (.inr ⟨l,q⟩)).elim
  exact .inr ⟨y,common.1,common.2,.inr ⟨u,a,hu⟩,.inr ⟨v,b,hv⟩⟩

private theorem append (xy : Link f g i t x y) (yz : High f g i t y z) :
    Link f g i t x z := by
  rcases yz with rfl|⟨v,b,hv⟩
  · exact xy
  rcases xy with a | ⟨c,l,r,a,d⟩
  · exact join P a (.inr ⟨v,b,hv⟩)
  have side : Together f g c z := (together b).imp (fun h => ⟨l,h.2⟩) (fun h => ⟨r,h.2⟩)
  exact .inr ⟨c,l,r,a,contract P d (.inr ⟨v,b,hv⟩) side⟩

theorem link_trans (xy : Link f g i t x y) (yz : Link f g i t y z) :
    Link f g i t x z := by
  rcases yz with a | ⟨_,_,_,a,b⟩
  · exact append P xy a
  · exact append P (append P xy a) b

private theorem high_parent (xy : High f g (i+1) t x y) (xp : Parent i x p)
    (yq : Parent i y q) : High f g i t p q := by
  rcases xy with rfl|⟨u,r,hu⟩
  · exact .inl ((parent P (parent_typed P xp).1).unique xp yq)
  by_cases ne : p = q
  · exact .inl ne
  obtain ⟨v,a,nv⟩ := old_parent P r xp yq ne
  refine .inr ⟨v,a,fun bad => ?_⟩
  rw [less P] at hu bad
  rcases P.order.linear u v (old_order P r) (old_order P a) with rfl|lt|lt
  · exact hu bad
  · exact hu (P.order.trans _ _ _ lt bad)
  · exact nv lt

/-- Equal parents need no similarity value. Otherwise the two projected
steps compose, whether or not the endpoints now lie in a common piece. -/
theorem link_parent (xy : Link f g (i+1) t x y) (xp : Parent i x p)
    (yq : Parent i y q) : Link f g i t p q := by
  rcases xy with a|⟨c,_,_,a,b⟩
  · exact .inl (high_parent P a xp yq)
  have hc : Node (i+1) c := by
    rcases a with rfl|⟨_,s,_⟩
    · exact (parent_typed P xp).1
    · exact (old_typed P s).2.1
  obtain ⟨r,hr,_⟩ := parent P hc
  exact join P (high_parent P a xp hr) (high_parent P b hr yq)

theorem candidate_symm (a : Candidate f g i x y u) :
    Candidate f g i y x u :=
  ⟨a.1,a.2.imp_right (link_symm P)⟩

theorem mixed_symm (a : mixed f g i x y u) :
    mixed f g i y x u :=
  ⟨fun b => a.separate (together_symm b),a.right,a.left,a.ne.symm,
    candidate_symm P a.best.1,fun v hv => a.best.2 v (candidate_symm P hv)⟩

end SimGlue
end VCSimpler.FO.Auxiliary.FaceWeight
