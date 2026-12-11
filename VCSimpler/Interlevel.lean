module

public import VCSimpler.NamedCharts
public import VCSimpler.LateBlock
public import VCSimpler.ProjectReceiver

/-! # Extending a finite chart match after projection below a limit -/

@[expose] public section

namespace VCSimpler.Reading

open Coding TauCeti

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]

theorem cover_next {ξ : Ordinal.{0}} {l : M → Stamp} (h : Lawful ξ l)
    {n} (xs : Fin n → M) (inj : Function.Injective xs) (x : M) :
    ∃ k, ∃ C : BaseChart (n+k), ∃ ys : Fin k → M, ExactDiagram C (Fin.append xs ys) ∧
      x ∈ Set.range (Fin.append xs ys) := by
  classical
  by_cases present : x ∈ Set.range xs
  · obtain ⟨i,rfl⟩ := present
    obtain ⟨k,C,ys,hd⟩ := realize_covers.mp h.covers n xs inj
    exact ⟨k,C,ys,hd,Fin.castAdd k i,by simp⟩
  obtain ⟨k,C,ys,hd⟩ := realize_covers.mp h.covers _ (Fin.snoc xs x)
    (Fin.snoc_injective_iff.mpr ⟨inj,present⟩)
  have castChart {u v : ℕ} (eq : u = v) (c : BaseChart u) (xs' : Fin v → M)
      (ok : ExactDiagram c (xs' ∘ Fin.cast eq)) : ∃ c' : BaseChart v, ExactDiagram c' xs' := by
    subst v; exact ⟨c,ok⟩
  rw [Fin.append_left_snoc] at hd
  obtain ⟨D,good⟩ := castChart _ C _ hd
  exact ⟨k+1,D,Fin.cons x ys,good,Fin.natAdd n 0,by simp⟩

/-- The same indexed finite chart contains both tuples, including all labels.
The coordinate map may repeat indices. -/
def Match {n} (l : M → Stamp) (k : N → Stamp) (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∃ m, ∃ C : BaseChart m, ∃ xs : Fin m → M, ∃ ys : Fin m → N, ∃ f : Fin n → Fin m,
    Names C xs ∧ Names C ys ∧ (∀ i, l (xs i) = k (ys i)) ∧ xs ∘ f = a ∧ ys ∘ f = b

namespace Match

variable {l : M → Stamp} {k : N → Stamp} {n} {a : Fin n → M} {b : Fin n → N}

theorem symm (h : Match l k a b) : Match k l b a := by
  obtain ⟨m,C,xs,ys,f,hx,hy,hs,ha,hb⟩ := h
  exact ⟨m,C,ys,xs,f,hy,hx,fun i => (hs i).symm,hb,ha⟩

theorem project (h : Match l k a b) (η : Ordinal.{0}) :
    Match (fun x => (l x).project η) (fun y => (k y).project η) a b := by
  obtain ⟨m,C,xs,ys,f,hx,hy,hs,ha,hb⟩ := h
  exact ⟨m,C,xs,ys,f,hx,hy,fun i => congrArg (Stamp.project η) (hs i),ha,hb⟩

theorem atomic {ξ : Ordinal.{0}} (u : Lawful ξ l) (v : Lawful ξ k) (h : Match l k a b) :
    SameAtomicType (L := chartLanguage) a b := by
  obtain ⟨m,C,xs,ys,f,hx,hy,_,rfl,rfl⟩ := h
  exact atomic_of_diagrams (diagram_of_names u hx) (diagram_of_names v hy) f

theorem extend {δ η : Ordinal.{0}} (hd : Order.IsSuccLimit δ) (he : η < δ)
    (u : Receiver δ l) (v : Receiver δ k) (h : Match l k a b) (x : M) :
    ∃ y : N, Match (fun z => (l z).project η) (fun z => (k z).project η)
      (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨m,C,xs,ys,f,hx,hy,hs,rfl,rfl⟩ := h
  obtain ⟨d,D,zs,diag,j,hj⟩ := cover_next u.1 xs (diagram_of_names u.1 hx).1 x
  let src := Fin.append xs zs
  let F : Chart (Fin (m+d)) δ := {
    tables := D.val, legal := D.property,label := l ∘ src, visible := fun i => u.1.visible _
    blocks := fun β hb => u.1.blocks D src (names_self diag) β hb }
  have fits : C.Fits D (Fin.castAdd d) := fits_of_names diag C _ (by simpa [Function.comp_def] using hx)
  let V := Finset.univ.image (Fin.castAdd (n := m) d)
  obtain ⟨G,ht,hmin,hr,hproj⟩ := F.minimal_at_limit hd he ((fits.2.1 Finset.univ).mp C.val.univ_closed)
  have base : G.base = D := Subtype.ext ht
  obtain ⟨ws,hn,hlabel⟩ := v.2 m C d G (base ▸ fits) hmin ys hy (fun i => by
    rw [hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    simpa [F,src] using (hs i).symm)
  let dst := Fin.append ys ws
  let g : Fin (n+1) → Fin (m+d) := Fin.snoc (Fin.castAdd d ∘ f) j
  refine ⟨dst j,m+d,D,src,dst,g,names_self diag,base ▸ hn,fun i => ?_,?_,?_⟩
  · exact (hproj i).symm.trans (congrArg (Stamp.project η) (hlabel i)).symm
  · funext i; induction i using Fin.lastCases <;> simp [src,g,Function.comp_def,hj]
  · funext i; induction i using Fin.lastCases <;> simp [dst,g,Function.comp_def]

end Match
end VCSimpler.Reading
