module

public import VCSimpler.Factor

/-! # One-point requests suffice for both minimal and grade-bounded reception -/

@[expose] public section

namespace VCSimpler.Reading

open Coding Chart FirstOrder FirstOrder.Language

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {need : Prop} {K : ℕ∞}

def OnePoint (ξ : Ordinal.{0}) (l : M → Stamp) (need : Prop) (K : ℕ∞) :=
  ∀ n (A : Chart (Fin n) ξ) (D : Chart (Fin (n+1)) ξ), A.Embeds D (Fin.castAddEmb 1) →
    (need → D.Fixed (Fin.castAddEmb 1)) → ↑D.topGrade ≤ K →
    ∀ xs, Occurs l A xs → ∃ ys : Fin 1 → M, Occurs l D (Fin.append xs ys)

theorem Occurs.pull (law : Lawful ξ l) {n m} {A : Chart (Fin n) ξ} {D : Chart (Fin m) ξ}
    {f : Fin n ↪ Fin m} {ys : Fin m → M} (o : Occurs l D ys) (h : A.Embeds D f) :
    Occurs l A (ys ∘ f) :=
  ⟨((diagram_of_names law o.1).2 _ _ f).mpr h.fits,fun i => (o.2 _).trans (h.label i).symm⟩

/-- Any pointwise restriction on the fresh choices propagates along a factorization. -/
theorem extend_inside (law : Lawful ξ l) (P : M → Prop)
    (p : ∀ n (A : Chart (Fin n) ξ) (D : Chart (Fin (n+1)) ξ), A.Embeds D (Fin.castAddEmb 1) →
      (need → D.Fixed (Fin.castAddEmb 1)) → ↑D.topGrade ≤ K →
      ∀ xs, Occurs l A xs → ∃ ys : Fin 1 → M, Occurs l D (Fin.append xs ys) ∧ ∀ i, P (ys i))
    {n m} {A : Chart (Fin n) ξ} {D : Chart (Fin m) ξ} {f : Fin n ↪ Fin m}
    (h : A.Embeds D f) (min : need → D.Fixed f) (bound : ↑D.topGrade ≤ K)
    {xs : Fin n → M} (occ : Occurs l A xs) (good : ∀ i, P (xs i)) :
    ∃ zs, Occurs l D zs ∧ zs ∘ f = xs ∧ ∀ i, P (zs i) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  have le : n ≤ m := by simpa using Fintype.card_le_of_injective _ f.injective
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨_,occ.pull law (Embeds.inverse (onto f) h),funext fun i =>
      congrArg xs ((onto f).symm_apply_apply i),fun i => good _⟩
  cases m with
  | zero => omega
  | succ m =>
  obtain ⟨B,b,t,rfl,hb,ht⟩ := h.factor lt
  have mb := fun hn => ht.fixed_comp.mp (min hn)
  have leB : B.topGrade ≤ D.topGrade := by simpa only [atGrade_self] using ht.atGrade_le ξ
  obtain ⟨ys,oy,hy,py⟩ := ih m (Nat.lt_succ_self m) hb (fun hn => (mb hn).2)
    ((ENat.natCast_le_natCast.mpr leB).trans bound)
  obtain ⟨k,e,eq⟩ := enumerate_node t
  have size : k = 1 := by
    have := Fintype.card_congr e; simp at this; omega
  subst k
  let E := D.reindex e
  have he : E.Embeds D e.toEmbedding := D.reindex_embeds e
  have hi := Embeds.inverse e he
  have step : B.Embeds E (Fin.castAddEmb 1) := by
    have h := ht.comp hi
    rwa [show t.trans e.symm.toEmbedding = Fin.castAddEmb 1 from
      Function.Embedding.ext fun i => e.symm_apply_eq.mpr (eq i).symm] at h
  have me (hn : need) : E.Fixed (Fin.castAddEmb 1) :=
    (he.fixed_comp.mp (show D.Fixed ((Fin.castAddEmb 1).trans e.toEmbedding) from
      (show (Fin.castAddEmb 1).trans e.toEmbedding = t from Function.Embedding.ext eq).symm ▸ (mb hn).1)).2
  have he' : E.topGrade ≤ D.topGrade := by simpa only [atGrade_self] using he.atGrade_le ξ
  obtain ⟨zs,oz,pz⟩ := p _ B E step me ((ENat.natCast_le_natCast.mpr he').trans bound) _ oy
  have ok : ∀ i, P (Fin.append ys zs i) := by
    intro i
    induction i using Fin.addCases <;> simp [py,pz]
  refine ⟨_,oz.pull law hi,?_,fun i => ok _⟩
  funext i
  change Fin.append ys zs (e.symm (t (b i))) = _
  rw [← eq,e.symm_apply_apply,Fin.append_left]
  exact congrFun hy i

theorem OnePoint.extend (p : OnePoint ξ l need K) (law : Lawful ξ l)
    {n m} {A : Chart (Fin n) ξ} {D : Chart (Fin m) ξ} {f : Fin n ↪ Fin m}
    (h : A.Embeds D f) (min : need → D.Fixed f) (bound : ↑D.topGrade ≤ K)
    {xs : Fin n → M} (occ : Occurs l A xs) :
    ∃ zs, Occurs l D zs ∧ zs ∘ f = xs := by
  obtain ⟨zs,hz,eq,_⟩ := extend_inside (need := need) (K := K) law (fun _ => True)
    (fun n B E e m b ys oy => (p n B E e m b ys oy).imp fun _ o => ⟨o,fun _ => trivial⟩)
    h min bound occ (fun _ => trivial)
  exact ⟨zs,hz,eq⟩

theorem OnePoint.finite (p : OnePoint ξ l need K) (law : Lawful ξ l)
    {n k} {A : Chart (Fin n) ξ} {D : Chart (Fin (n+k)) ξ}
    (h : A.Embeds D (Fin.castAddEmb k)) (min : need → D.Fixed (Fin.castAddEmb k))
    (bound : ↑D.topGrade ≤ K) {xs} (occ : Occurs l A xs) :
    ∃ ys : Fin k → M, Occurs l D (Fin.append xs ys) := by
  obtain ⟨zs,o,rfl⟩ := p.extend law h min bound occ
  exact ⟨zs ∘ Fin.natAdd n,
    (congrArg (Occurs l D) (Fin.append_castAdd_natAdd (m := n) (n := k) (f := zs))).mpr o⟩

def Lawful.namedChart {l : M → Stamp} (law : Lawful ξ l) {n} (a : BaseChart n) (xs : Fin n → M)
    (named : Names a xs) : Chart (Fin n) ξ where
  tables := a.val
  legal := a.property
  label := l ∘ xs
  visible _ := law.visible _
  blocks β hb := law.blocks a xs named β hb

theorem receives_of_one (law : Lawful ξ l) (p : OnePoint ξ l True ⊤) : Receives ξ l := by
  intro n a k D fit hm xs named labels
  exact p.finite law (fit.embeds_of_labels (A := law.namedChart a xs named) labels)
    (fun _ => by simpa only [Fixed,carrier,Finset.map_eq_image,Fin.coe_castAddEmb] using hm)
    le_top ⟨named,fun _ => rfl⟩

/-- The base of the hierarchy is precisely the countable-model sentence on its
fixed carrier. The equivalence also holds for carriers of any cardinality. -/
theorem receiver_zero_iff : Receiver 0 (fun _ : M => none) ↔ SentenceInf.Realize sentence M := by
  rw [Coding.realize_sentence]
  constructor
  · rintro ⟨law, recv⟩
    refine ⟨⟨law.infinite, realize_covers.mp law.covers⟩, ?_⟩
    intro n a d hd xs hx
    have htop : finalTop (Chart.allTop d).label = Finset.univ := by
      ext; simp [finalTop, Chart.allTop]
    obtain ⟨ys, hys, _⟩ := recv n a 1 (Chart.allTop d) hd.1 (htop ▸ hd.2) xs hx (fun _ => rfl)
    exact ⟨ys, hys⟩
  · rintro ⟨⟨hinf, hcov⟩, req⟩
    have law : Lawful 0 (fun _ : M => none) :=
      ⟨hinf,realize_covers.mpr hcov,fun _ => rfl,fun _ _ _ _ h => (not_lt_of_ge bot_le h).elim⟩
    refine ⟨law,receives_of_one law ?_⟩
    intro n a D hf hm _ xs hx
    have htop : finalTop D.label = Finset.univ := by ext; simp [finalTop, Chart.label_zero]
    obtain ⟨ys,hys⟩ := req n a.base D.base ⟨hf.fits,by
      simpa only [Fixed,carrier,htop,Finset.map_eq_image,Fin.coe_castAddEmb] using hm trivial⟩ xs hx.1
    exact ⟨ys,hys,fun i => (D.label_zero i).symm⟩

end VCSimpler.Reading
