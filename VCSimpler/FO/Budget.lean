module

public import VCSimpler.FO.Intrinsic
public import VCSimpler.FO.Fitting

/-! # The strict budget and the recursive class of admitted profiles -/

@[expose] public section

namespace VCSimpler.FO.Intrinsic

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {n m k j : ℕ} {ξ : Ordinal.{0}}

/-- The size bound is already in Offer.small. -/
def Affordable (o : Offer j) := ∀ S x, o.copy.tables.row S x < j

private abbrev Code (j n : ℕ) :=
  (Finset (Fin n) → Prop) × (Finset (Fin n) → Finset (Fin n) → Prop) ×
    (Finset (Fin n) → Fin n → Fin j)

private def encode (o : {o : Offer j // Affordable o}) :
    Σ a : Fin j, Σ k : Fin j, Code j (a.val + k.val) :=
  ⟨⟨o.val.a,(Nat.le_add_right ..).trans_lt o.val.small⟩,
    ⟨o.val.k,(Nat.le_add_left ..).trans_lt o.val.small⟩,
    o.val.copy.tables.closed,o.val.copy.tables.Thin,fun S x => ⟨_,o.property S x⟩⟩

theorem bounded_finite (j : ℕ) : Finite {o : Offer j // Affordable o} := by
  classical
  apply Finite.of_injective encode
  rintro ⟨⟨a,k,b,c,h,m,t,s⟩,u⟩ ⟨⟨a',k',b',c',h',m',t',s'⟩,u'⟩ eq
  simp only [encode,Sigma.mk.injEq,Fin.mk.injEq] at eq
  obtain ⟨rfl,e⟩ := eq
  have e' := eq_of_heq e
  simp only [Sigma.mk.injEq,Fin.mk.injEq] at e'
  obtain ⟨rfl,w⟩ := e'
  have E := eq_of_heq w
  simp only [Prod.mk.injEq] at E
  obtain ⟨cl,od,r⟩ := E
  have same {v : ℕ} {X Y : Block v 0} (eq : X.tables = Y.tables) : X = Y := by
    apply Chart.ext_tables_label eq
    funext x
    have z (w : Stamp) : w.project 0 = none := by cases w <;> simp [Stamp.project]
    exact (X.visible x).symm.trans ((z _).trans ((z _).symm.trans (Y.visible x)))
  have ec : c = c' := same (Tables.ext_data (fun S => iff_of_eq (congrFun cl S))
    (fun S T => iff_of_eq (congrFun (congrFun od S) T))
    (fun S x _ => congrArg Fin.val (congrFun (congrFun r S) x)))
  subst c'
  have eb : b = b' := same (h.tables_eq.trans h'.tables_eq.symm)
  subst b'
  rfl

/-- Admission of the proper parts and the strict intrinsic test.
Trivial requests are already witnessed by the root. -/
def Admitted (n : ℕ) (b : Block n 0) : Prop :=
  (∀ m, m < n → ∀ (d : Block m 0) (f : Fin m ↪ Fin n), d.Embeds b f → Admitted m d) ∧
  ∀ j, j < n → ∀ o : Offer j, Affordable o → Admitted (o.a+o.k) o.copy →
    ∀ f, ¬ Missing o b f
termination_by n
decreasing_by
  · assumption
  · exact o.small.trans (by assumption)

noncomputable instance (j : ℕ) :
    Fintype {o : Offer j // Affordable o ∧ Admitted (o.a+o.k) o.copy} := by
  letI := bounded_finite j
  exact @Fintype.ofFinite _ (by
    apply Finite.of_injective
      (f := fun x : {o : Offer j // Affordable o ∧ Admitted (o.a+o.k) o.copy} =>
        (⟨x.val,x.property.1⟩ : {o : Offer j // Affordable o}))
    exact fun _ _ e => Subtype.ext (congrArg (fun p : {o : Offer j // Affordable o} => p.val) e))

abbrev Entry (j : ℕ) := {o : Offer j // Affordable o ∧ Admitted (o.a+o.k) o.copy}

noncomputable def strict : Lists where
  count j := Fintype.card (Entry j)
  offer j i := ((Fintype.equivFin (Entry j)).symm i).val

theorem strict_ok (j i) :
    Admitted ((strict.offer j i).a + (strict.offer j i).k) (strict.offer j i).copy :=
  ((Fintype.equivFin (Entry j)).symm i).property.2

variable {a : Block n 0} {b : Block m 0} {c : Block k 0}

/-- Every indexed copy, including a reindexing of the whole, is admitted. -/
theorem hereditary (ok : Admitted m b) {f : Fin n ↪ Fin m} (h : a.Embeds b f) :
    Admitted n a := by
  rw [Admitted] at ok
  have le : n ≤ m := by simpa using Fintype.card_le_of_injective f f.injective
  rcases le.lt_or_eq with lt | rfl
  · exact ok.1 n lt a f h
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  have inv : b.Embeds a e.symm.toEmbedding := Chart.Embeds.inverse e h
  rw [Admitted]
  refine ⟨fun l lt d _ p => ok.1 _ lt d _ (p.comp h),?_⟩
  rintro j lt o cost small g ⟨⟨S,cl,ne,sz,sub⟩,root,absent⟩
  apply ok.2 j lt o cost small (g.trans f)
  have h0 : (zero a).Embeds (zero b) f :=
    ⟨h.closed,h.order,h.row,fun x => congrArg (Stamp.project 0) (h.label x)⟩
  have back : (zero b).Embeds (zero a) e.symm.toEmbedding :=
    ⟨inv.closed,inv.order,inv.row,fun x => congrArg (Stamp.project 0) (inv.label x)⟩
  refine ⟨⟨S.map f,(h.closed _).mp cl,map_proper _ ne,by simpa using sz,?_⟩,
    root.comp h0,?_⟩
  · unfold carrier
    rw [← Finset.map_map]
    exact Finset.map_subset_map.mpr sub
  · rintro ⟨w,emb,eq⟩
    apply absent
    refine ⟨_,emb.comp back,?_⟩
    apply Function.Embedding.ext
    intro i
    have he : w (Fin.castAdd o.k i) = e (g i) := DFunLike.congr_fun eq i
    change e.symm (w (Fin.castAdd o.k i)) = _
    rw [he,e.symm_apply_apply]

theorem factor_map {f : Fin n ↪ Fin k} {g : Fin m ↪ Fin k}
    (u : a.Embeds c f) (v : b.Embeds c g) (sub : carrier f ⊆ carrier g) :
    ∃ p, a.Embeds b p ∧ p.trans g = f := by
  have pre i : ∃ x, g x = f i := by
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp (sub (Finset.mem_map_of_mem f (Finset.mem_univ i)))
    exact ⟨x,hx⟩
  choose w hw using pre
  let p : Fin n ↪ Fin m := ⟨w,fun i j e => f.injective (by rw [← hw,← hw j,e])⟩
  have eq : p.trans g = f := Function.Embedding.ext hw
  refine ⟨p,⟨fun S => ?_,fun S T => ?_,fun S i hi => ?_,fun x => ?_⟩,eq⟩
  · rw [v.closed,Finset.map_map,eq,u.closed]
  · rw [v.order,Finset.map_map,Finset.map_map,eq,u.order]
  · rw [v.row _ _ (Finset.mem_map_of_mem _ hi),Finset.map_map,eq,show g (p i) = f i from hw i]
    exact u.row S i hi
  · rw [v.label,show g (p x) = f x from hw x,u.label]

theorem factor {f : Fin n ↪ Fin k} {g : Fin m ↪ Fin k}
    (u : a.Embeds c f) (v : b.Embeds c g) (sub : carrier f ⊆ carrier g) :
    ∃ p, a.Embeds b p := by
  obtain ⟨p,h,_⟩ := factor_map u v sub
  exact ⟨p,h⟩

theorem admission_iff (C : Block n ξ) :
    Admitted n (zero C) ↔ Covered Admitted C ∧ ∀ j i f, ¬ Missing (strict.offer j i) C f := by
  have proj : zero (zero C) = zero C := Chart.project_project C _ _
  have same (j) (o : Offer j) (f) : Missing o (zero C) f ↔ Missing o C f := by
    unfold Missing Occurs
    rw [proj]
    rfl
  constructor
  · intro h
    rw [Admitted] at h
    constructor
    · intro V cl ne
      let p := (Fintype.equivFin V).symm.toEmbedding.trans (Function.Embedding.subtype _)
      have eq : carrier p = V := by
        ext x
        simp only [carrier,Finset.mem_map,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨u,rfl⟩
          exact ((Fintype.equivFin V).symm u).property
        · intro hx
          refine ⟨Fintype.equivFin V ⟨x,hx⟩,?_⟩
          simp [p]
      have cp : (zero C).tables.closed (carrier p) := by rw [eq]; exact cl
      have lt : Fintype.card V < n := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne)
      have e := (zero C).restrict_embeds p cp
      exact ⟨_,lt,_,_,h.1 _ lt _ _ e,e,eq.ge⟩
    · intro j i f miss
      exact h.2 j miss.bound _ ((Fintype.equivFin (Entry j)).symm i).property.1
        (strict_ok j i) f ((same _ _ _).mpr miss)
  · rintro ⟨covered,complete⟩
    rw [Admitted]
    constructor
    · intro m lt b f e
      have ne : carrier f ≠ Finset.univ := by
        intro eq
        have := congrArg Finset.card eq
        simp [carrier] at this
        omega
      obtain ⟨_,_,_,_,ok,large,sub⟩ :=
        covered (carrier f) ((e.closed _).mp b.tables.univ_closed) ne
      obtain ⟨g,emb⟩ := factor e large sub
      exact hereditary ok emb
    · intro j _ o cost ok f
      rw [same]
      let x : Entry j := ⟨o,cost,ok⟩
      have done := complete j (Fintype.equivFin (Entry j) x)
      have eq : strict.offer j (Fintype.equivFin (Entry j) x) = o :=
        congrArg (fun z : Entry j => z.val) ((Fintype.equivFin (Entry j)).symm_apply_apply x)
      rw [eq] at done
      exact done f

/-- The completion in the intrinsic admissibility lemma, with the
actual recursive budget and simultaneous control of all earlier cuts. -/
theorem finish {C : Block n ξ} (h : Covered Admitted C) :
    ∃ m, ∃ (D : Block m ξ) (l : Fin n ↪ Fin m), Keeps C D l ∧ Admitted m (zero D) := by
  obtain ⟨m,D,l,kept,ok,done⟩ := strict.finish strict_ok h
  exact ⟨m,D,l,kept,(admission_iff D).mpr ⟨ok,done⟩⟩

theorem Keeps.retain {C : Block m ξ} {D : Block k ξ} {B : Block n ξ}
    {f : Fin n ↪ Fin m} {l : Fin m ↪ Fin k} (h : Keeps C D l) (lt : n < m)
    (e : B.Embeds C f) : B.Embeds D (f.trans l) := by
  have base : (zero B).Embeds (zero C) f :=
    ⟨e.closed,e.order,e.row,fun i => congrArg (Stamp.project 0) (e.label i)⟩
  have e' := (h.embeds lt).mp base
  exact ⟨e'.closed,e'.order,e'.row,fun i => (e.label i).trans (h.label _)⟩

theorem covered_product {C : Block n ξ} {D : Block m ξ} {G : Block k ξ}
    {l : Fin n ↪ Fin k} {r : Fin m ↪ Fin k}
    (left : n < k) (right : m < k) (ca : Admitted n (zero C)) (da : Admitted m (zero D))
    (hl : C.Embeds G l) (hr : D.Embeds G r)
    (geom : ∀ V, G.tables.closed V ↔ V = Finset.univ ∨ (C.piece l).closed V ∨
        (D.piece r).closed V) : Covered Admitted G := by
  intro V hv ne
  rcases ((geom V).mp hv).resolve_left ne with old | new
  · exact ⟨_,left,_,l,ca,⟨hl.closed,hl.order,hl.row,fun i => congrArg (Stamp.project 0) (hl.label i)⟩,old.1⟩
  · exact ⟨_,right,_,r,da,⟨hr.closed,hr.order,hr.row,fun i => congrArg (Stamp.project 0) (hr.label i)⟩,new.1⟩

/-- Both sides are proper. The root-first listing always gives a
placement. The two inclusions below have the prescribed intersection. -/
theorem amalgamate {a : ℕ} {A : Block a ξ} {C : Block n ξ} {D : Block m ξ}
    {f : Fin a ↪ Fin n} {g : Fin a ↪ Fin m} (p : Placement f g (Fin k))
    (left : n < k) (right : m < k) (ca : Admitted n (zero C)) (da : Admitted m (zero D))
    (hc : A.Embeds C f) (hd : A.Embeds D g) :
    ∃ t, ∃ (H : Block t ξ) (u : Fin k ↪ Fin t),
      Admitted t (zero H) ∧ C.Embeds H (p.left.trans u) ∧ D.Embeds H (p.right.trans u) ∧
      (∀ β, β ≤ ξ → H.atGrade β = max (C.atGrade β) (D.atGrade β)) ∧
      (∀ β, β ≤ ξ → MinimalAt D g β → MinimalAt H (p.left.trans u) β) ∧
      (p.protectLeft → D.topGrade ≤ C.topGrade → ¬ C.Fixed f → C.Flat → H.Fixed (p.left.trans u)) := by
  obtain ⟨G,hl,hr,geom,grade,minimal,prot⟩ := product p hc hd
  obtain ⟨t,H,u,h,ok⟩ := finish (covered_product left right ca da hl hr geom)
  refine ⟨_,_,_,ok,h.retain left hl,h.retain right hr,
    fun β b => (h.grade β b).trans (grade β),?_,?_⟩
  · intro β b dm
    unfold MinimalAt carrier
    rw [← Finset.map_map,h.minimal β b]
    exact minimal β dm
  · intro on full free flat
    unfold Fixed carrier
    rw [← H.start_eq_top,← Finset.map_map,h.minimal ξ le_rfl,G.start_eq_top]
    exact prot on full free flat

theorem fit_admitted {a : ℕ} {A : Block a ξ} {C : Block n ξ} {D : Block m ξ}
    {f : Fin a ↪ Fin n} {g : Fin a ↪ Fin m} (p : Placement f g (Fin k)) (protect : p.protectLeft)
    (left : n < k) (right : m < k) (ca : Admitted n (zero C)) (da : Admitted m (zero D))
    (hc : A.Embeds C f) (hd : A.Embeds D g)
    (nonmin : ¬ C.Fixed f) (full : D.topGrade ≤ C.topGrade)
    (shared : ∀ i ∈ finalTop A.label, D.topGrade ≤ C.tables.row (finalTop C.label) (f i)) :
    ∃ t, ∃ (H : Block t ξ) (u : Fin k ↪ Fin t),
      Admitted t (zero H) ∧ C.Embeds H (p.left.trans u) ∧ D.Embeds H (p.right.trans u) ∧
      H.Fixed (p.left.trans u) := by
  obtain ⟨G,hl,hr,minimal,geom⟩ := FO.fit p protect hc hd nonmin full shared
  obtain ⟨t,H,u,h,ok⟩ := finish (covered_product left right ca da hl hr geom)
  refine ⟨_,_,_,ok,h.retain left hl,h.retain right hr,?_⟩
  unfold Fixed carrier
  rw [← H.start_eq_top,← Finset.map_map,h.minimal ξ le_rfl,G.start_eq_top]
  exact minimal

end VCSimpler.FO.Intrinsic
