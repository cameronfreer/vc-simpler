module

public import VCSimpler.ColoredStrip
public import VCSimpler.Context
public import VCSimpler.Palette

/-! # Forgetting the names of the colors

A single representative of the requested color suffices, since the scheme
requests only one new point. The proof applies at every stage.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {c : M → ℕ}

def Pattern {n} (a b : Fin n → ℕ) : Prop := ∀ i j, a i = a j ↔ b i = b j

def ColorRequests (ξ : Ordinal.{0}) (l : M → Stamp) (c : M → ℕ)
    (test : ∀ {n}, (Fin n → ℕ) → (Fin n → ℕ) → Prop) : Prop :=
  ∀ (A : Context ξ l) (D : Chart (Fin (A.size+1)) ξ) (d : Fin (A.size+1) → ℕ),
    A.chart.Embeds D (Fin.castAddEmb 1) → D.Fixed (Fin.castAddEmb 1) →
    D.tables.ColorLaw d → test (d ∘ Fin.castAdd 1) (c ∘ A.point) →
    ∃ xs, Occurs l D xs ∧ (∀ i, xs (Fin.castAdd 1 i) = A.point i) ∧ test d (c ∘ xs)

theorem pattern_of_named (recv : ColorRequests ξ l c Eq) :
    ColorRequests ξ l c Pattern := by
  intro A D d hd m dc h
  obtain ⟨e,eq⟩ := Palette.rename h
  have ec : D.tables.ColorLaw (e ∘ d) := by
    intro V B cl small fix x hx
    obtain ⟨y,hy,hv,col⟩ := dc cl small fix x hx
    exact ⟨y,hy,hv,congrArg e col⟩
  obtain ⟨xs,o,front,names⟩ := recv A D _ hd m ec (funext eq)
  refine ⟨xs,o,front,?_⟩
  rw [← names]
  exact fun _ _ => e.injective.eq_iff.symm

theorem named_of_pattern (law : Lawful ξ l) (onto : Function.Surjective c)
    (valid : ∀ C : Context ξ l, C.chart.tables.ColorLaw (c ∘ C.point))
    (recv : ColorRequests ξ l c Pattern) : ColorRequests ξ l c Eq := by
  intro A D d hd m dc h
  obtain ⟨z,hz⟩ := onto (d (Fin.natAdd A.size (0 : Fin 1)))
  obtain ⟨C,cover⟩ := exists_cover law (Sum.elim A.point (fun _ : Unit => z))
  have ac : A ≤ C := by
    rintro _ ⟨i,rfl⟩
    exact cover ⟨Sum.inl i,rfl⟩
  obtain ⟨j,hj⟩ := cover (show z ∈ _ from ⟨Sum.inr (),rfl⟩)
  let f : Fin A.size ↪ Fin C.size := ⟨inclusion ac,(chart_fits law ac).1⟩
  let g := donorInclusion f 1
  let p : Fin (C.size+1) → ℕ := Fin.append (c ∘ C.point) (d ∘ Fin.natAdd A.size)
  have left (i) : p (Fin.castAdd 1 i) = c (C.point i) := by simp [p]
  have right : p ∘ g = d := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Function.comp_apply,show g (Fin.castAdd 1 i) = _ from donor_left f 1 i,left]
      exact (congrArg c (point_inclusion ac i)).trans (congrFun h i).symm
    | right i => simp [g,p,donor_right]
  have lp : C.chart.tables.ColorLaw (p ∘ Fin.castAdd 1) := by
    rw [show p ∘ Fin.castAdd 1 = c ∘ C.point from funext left]
    exact valid C
  have rp : D.tables.ColorLaw (p ∘ g) := by rw [right]; exact dc
  obtain ⟨G,hl,hr,gc,_,fix,_⟩ := plain_strip (chart_embeds law ac) hd p lp rp
  obtain ⟨ys,occ,front,pat⟩ := recv C G p hl (fix.mpr m) gc
    (fun i j => by simp only [Function.comp_apply,left])
  have root (i) : ys (g (Fin.castAdd 1 i)) = A.point i := by
    rw [show g (Fin.castAdd 1 i) = _ from donor_left f 1 i,front]
    exact point_inclusion ac i
  refine ⟨ys ∘ g,⟨((diagram_of_names law occ.1).2 _ _ g).mpr hr.fits,
    fun i => (occ.2 _).trans (hr.label i).symm⟩,root,?_⟩
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply,root]
    exact congrFun h i
  | right i =>
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    have witness : p (Fin.castAdd 1 j) = p (g (Fin.natAdd A.size 0)) := by
      rw [left,hj,hz]
      exact (congrFun right _).symm
    have same := (pat _ _).mp witness
    simp only [Function.comp_apply,front,hj,hz] at same
    exact same

theorem names_iff_pattern (law : Lawful ξ l) (onto : Function.Surjective c)
    (valid : ∀ C : Context ξ l, C.chart.tables.ColorLaw (c ∘ C.point)) :
    ColorRequests ξ l c Eq ↔ ColorRequests ξ l c Pattern :=
  ⟨pattern_of_named,named_of_pattern law onto valid⟩

end VCSimpler.Reading
