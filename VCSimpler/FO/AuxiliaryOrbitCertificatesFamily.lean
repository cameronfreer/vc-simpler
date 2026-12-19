module

public import VCSimpler.FO.AuxiliaryOrbitCertificatesComplete
public import VCSimpler.FO.TriangleEffectivePositiveFree

/-! # Enumerating actual formulas for the certified orbits -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language PrimeEffective EffectiveSearch EffectiveAge PrimeModel AgeProof
open EffectivePositive TriangleGraph.EffectiveTests
open scoped EffectiveSearch.Graph

variable {G : SimpleGraph ℕ} {f : ℕ → ℕ} {p q : Code}

def orbitCode (f : ℕ → ℕ) (n : ℕ) (q : Code) :=
  Unbind.code n (f (closeCode (q.1 - n) (matrixCode q)))

theorem orbitFormula (M : Models G) (hf : Correct graphTheory f) (w : Witness G p q) :
    letI := HubFormulas.model G
    ∃ φ : Test p.1, φ.code = orbitCode f p.1 q ∧
      (∀ x y, φ.Realize x → φ.Realize y → ∃ σ : G ≃g G, ∀ i, σ (x i) = y i) ∧
      ∃ e : graph p ↪g G, φ.Realize e := by
  let := HubFormulas.model G
  have : ℕ ⊨ graphTheory := M
  obtain ⟨n,a⟩ := q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show p.1 ≤ n from w.1.1)
  let q : Code := (p.1+k,a)
  have mat : Codes (p.1+k) (matrixCode q) (fun _ H v =>
      Function.Injective v ∧ ∀ i j, H.Adj (v i) (v j) ↔ (graph q).Adj i j) :=
    ⟨matrix q,code_matrix q,fun _ H v => realize_matrix H q v⟩
  obtain ⟨ψ,hψ,r⟩ := bind (n := p.1) (m := k) mat
  obtain ⟨hp,he,_⟩ := hf.typed_spec ψ
  obtain ⟨φ,_,_,pack⟩ := Free.split_positive (n := p.1) (k := 0) hp he
  have eq (x : Fin p.1 → ℕ) : Formula.Realize φ x ↔ ψ.Realize (@default (Empty → ℕ) Unique.instInhabited) x := by
    rw [hf.realize_iff ψ x,← pack,Free.pack,BoundedFormula.realize_relabel]
    rw [Subsingleton.elim (x ∘ Fin.natAdd p.1 : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
    rfl
  have hit (x : Fin p.1 → ℕ) (hx : Formula.Realize φ x) : ∃ e : graph q ↪g G, ∀ i, e (w.1.emb i) = x i := by
    obtain ⟨y,i,b⟩ := (r _ G x).mp ((eq x).mp hx)
    exact ⟨⟨⟨Fin.append x y,i⟩,fun {i j} => b i j⟩,fun i => Fin.append_left x y i⟩
  refine ⟨φ,?_,?_,?_⟩
  · have h := hf.typed_code ψ
    rw [← pack,Free.pack,hψ] at h
    change φ.code = Unbind.code p.1 (f (closeCode (p.1+k-p.1) (matrixCode q)))
    rw [Nat.add_sub_cancel_left,← h,Unbind.code_relabel]
  · intro x y hx hy
    obtain ⟨b,hb⟩ := hit x hx
    obtain ⟨c,hc⟩ := hit y hy
    obtain ⟨σ,hs⟩ := w.2.2.2 b c
    exact ⟨σ,fun i => by rw [← hb,← hc]; exact hs _ i.isLt⟩
  · obtain ⟨e⟩ := (inAge_iff M).mp w.2.2.1
    refine ⟨e.comp w.1.emb,(eq _).mpr ((r _ G _).mpr ⟨e ∘ Fin.natAdd p.1,?_⟩)⟩
    have hh : Fin.append (⇑(e.comp w.1.emb)) (e ∘ Fin.natAdd p.1) = e := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    rw [hh]
    exact ⟨e.injective,fun _ _ => e.map_rel_iff⟩

theorem orbitFamily (M : Models G) (c : GraphCandidate G)
    (ha : REPred (consequences graphTheory)) : OrbitFamily G := by
  let := HubFormulas.model G
  obtain ⟨f,cf,hf⟩ := graphTheory_effective_positive ha
  have age : ComputablePred Valid := computable_of_re ha
  obtain ⟨u,cu,hu⟩ := ((supply_iff M (c.weak_limit M).1).mpr (enumerableBases ha)).selector age
  have code : Computable fun p : Code => (p.1,orbitCode f p.1 (u p)) :=
    Computable.fst.pair (Unbind.prim_code.to_comp.comp .fst (cf.comp
      (primrec_closeCode.to_comp.comp (Primrec.nat_sub.to_comp.comp
        (Computable.fst.comp cu) .fst) (primrec_matrixCode.to_comp.comp cu))))
  have re : REPred fun x : Code => ∃ p, Valid p ∧ (p.1,orbitCode f p.1 (u p)) = x := by
    exact REPred.exists ((preimage age .snd).to_re.and
      (preimage (Primrec.eq (α := Code)).computablePred ((code.comp .snd).pair .fst)).to_re)
  refine ⟨_,re,?_,?_⟩
  · rintro _ _ ⟨p,hp,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨φ,e,s,_⟩ := orbitFormula M hf (hu p hp)
    exact ⟨φ,e,s⟩
  · intro p hp
    obtain ⟨φ,e,_,b,hb⟩ := orbitFormula M hf (hu p hp)
    exact ⟨φ,b,⟨p,hp,by rw [e]⟩,hb⟩

end VCSimpler.FO.Auxiliary.OrbitCertificates
