module

public import VCSimpler.Mutual
public import VCSimpler.TerminalAlternative

/-! # Countably many potential isomorphism types of terminal receivers at any stage -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Chart Set

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

theorem Receiver.one (h : Receiver ξ l) : OnePoint ξ l True ⊤ := by
  intro n A D emb min _ xs occ
  exact h.2 n A.base 1 D emb.fits
    (by simpa only [Fixed,carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using min trivial)
    xs occ.1 (fun i => (occ.2 i).trans (emb.label i))

theorem Receiver.copy {n m} {A : Chart (Fin n) ξ} {G : Chart (Fin m) ξ} {f : Fin n ↪ Fin m}
    (h : Receiver ξ l) (emb : A.Embeds G f) (fix : G.Fixed f) {xs} (a : Occurs l A xs) :
    ∃ zs, Occurs l G zs ∧ range xs ⊆ range zs := by
  obtain ⟨zs,occ,rfl⟩ := h.one.extend h.1 emb (fun _ => fix) le_top a
  exact ⟨zs,occ,range_comp_subset_range ..⟩

theorem potential_of_determining {n m} {C : Chart (Fin n) ξ} {D : Chart (Fin m) ξ}
    {xs : Fin n → M} {ys : Fin m → N} (u : Receiver ξ l) (v : Receiver ξ k)
    (src : Occurs l C xs) (dst : Occurs k D ys)
    (hm : Determines l (range xs) ξ) (hn : Determines k (range ys) ξ)
    (grade : C.topGrade = D.topGrade) (flat : C.Flat ↔ D.Flat) :
    PotentialIso (L := chartLanguage) M N := by
  obtain ⟨_,G,_,_,hl,hr,ml,mr⟩ := mutual_of_grade_flat grade flat
  obtain ⟨as,oa,ia⟩ := u.copy hl ml src
  obtain ⟨bs,ob,ib⟩ := v.copy hr mr dst
  exact (compare_exact_above u.1 v.1 (exact_above_determining u hm)
    (exact_above_determining v hn) G as bs oa ob ia ib).1

abbrev Tag := (ℕ × Bool) ⊕ ℕ∞

noncomputable def tag : Key ξ → Tag := by
  classical
  exact Sum.map (fun s => (s.2.topGrade,decide s.2.Flat)) id

theorem potential_of_tag (u : Receiver ξ l) (v : Receiver ξ k)
    {s t : Key ξ} (hs : HasKey l s) (ht : HasKey k t) (eq : tag s = tag t) :
    PotentialIso (L := chartLanguage) M N := by
  classical
  rcases s with ⟨n,C⟩ | i <;> rcases t with ⟨m,D⟩ | j <;> simp [tag] at eq
  · obtain ⟨xs,src,hm⟩ := hs
    obtain ⟨ys,dst,hn⟩ := ht
    exact potential_of_determining u v src dst hm hn eq.1 eq.2
  · subst j
    let E := (Chart.allTop Uniform.emptyChart).promote (show 0 ≤ ξ from bot_le)
    exact (compare_exact_above u.1 v.1 (P := boundedClass ξ i) (sm := ∅) (sn := ∅) hs ht
      E Fin.elim0 Fin.elim0 ⟨names_empty u.1,fun i => Fin.elim0 i⟩
      ⟨names_empty v.1,fun i => Fin.elim0 i⟩ (empty_subset _) (empty_subset _)).1

theorem terminal_key (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ)) :
    ∃ s : Key ξ, HasKey l s := by
  classical
  by_cases seed : ∃ C : Context ξ l, Determines l (range C.point) ξ
  · obtain ⟨C,det⟩ := seed
    exact ⟨.inl ⟨C.size,C.chart⟩,C.point,C.occurs,det⟩
  push Not at seed
  exact ⟨.inr (Context.gradeBound ξ l),terminal_exact rec terminal seed⟩

end VCSimpler.Reading
