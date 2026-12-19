module

public import VCSimpler.InitialChart
public import VCSimpler.EarlierRoot
public import VCSimpler.PairCoding
public import VCSimpler.NeighborCopy

/-! # Coding above a prescribed determining chart

When the initial chart must remain determining, require each later
point to be forced by a finite set of earlier points. A fresh copy attached to one old
point by a closed pair provides such a step even at height zero.
-/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower

open Chart Set Ordinal

variable {w : Height} {X : Type} {K : ℕ∞} {need : Prop} {e : Index ≃ X}

private def Forced (x : X) (S T : Set (Node w X K)) :=
  ∃ B ∈ T, x ∈ range B.pt ∧ ∃ A ∈ S,
    B.c.tables.MinimalOver (finalTop B.c.label) (Reading.indices B.pt (range A.pt))

private def Has (S : Set (Node w X K)) (x : X) :=
  ∃ A ∈ S, x ∈ range A.pt

private def Later (need : Prop) (g : Index → X) (x : X) (S T : Set (Node w X K)) :
    Task w X K → Prop
  | .inl i => Has S (g i) → Paired T (g i) x
  | .inr ⟨A,D⟩ => A ∈ S → A.c.Embeds D (Fin.castAddEmb 1) →
      (need → D.Fixed (Fin.castAddEmb 1)) → D.topGrade ≤ K → ∃ B ∈ T, Accepts A D B

private theorem force_extra {S T : Set (Node w X K)} {x : X}
    {A : Node w X K} (ha : A ∈ S) (E : A.Extra x) (he : E.node ∈ T)
    (fixed : E.c.Fixed (Fin.castAddEmb 1)) : Forced x S T := by
  refine ⟨_,he,E.last,_,ha,fixed.mono ?_⟩
  intro i h
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
  exact Reading.mem_indices.mpr ⟨j,(Fin.append_left A.pt (fun _ : Fin 1 => x) j).symm⟩

private theorem link {x y : X} {S : Set (Node w X K)} (hs : Good S)
    (fresh : ∀ B ∈ S, x ∉ range B.pt) (hy : Has S y) :
    ∃ T, Step x S T ∧ Forced x S T ∧ Paired T y x := by
  obtain ⟨A,ha,i,rfl⟩ := hy
  obtain ⟨D,P,emb,m,fit,_⟩ := Reading.simple_neighbor A.c i
  have bound : D.topGrade ≤ K := by rw [← emb.fixed_grade m]; exact A.bound
  let E : A.Extra x := ⟨D,emb,bound,fresh A ha⟩
  obtain ⟨T,step,he⟩ := add hs fresh ha E
  refine ⟨T,step,force_extra ha E he m,_,he,P,_,fit,?_⟩
  funext j
  fin_cases j
  · exact Fin.append_left A.pt (fun _ : Fin 1 => x) i
  · exact Fin.append_right A.pt (fun _ : Fin 1 => x) 0

private theorem run_later (F : Chart (Fin 1) w.ξ) (bound : F.topGrade ≤ K)
    (need : Prop) (g : Index → X) (x : X) (S : Set (Node w X K))
    (hs : Good S) (fresh : ∀ B ∈ S, x ∉ range B.pt) (t : Task w X K) :
    ∃ T, Step x S T ∧ (need → (∃ y, Has S y) → Forced x S T) ∧ Later need g x S T t := by
  have skip : ∃ T, Step x S T ∧ (need → (∃ y, Has S y) → Forced x S T) := by
    by_cases h : ∃ y, Has S y
    · obtain ⟨T,p,f,_⟩ := link hs fresh h.choose_spec
      exact ⟨T,p,fun _ _ => f⟩
    obtain ⟨T,p⟩ := start_point F bound hs fresh
    exact ⟨T,p,fun _ y => (h y).elim⟩
  rcases t with i | ⟨A,D⟩
  · by_cases h : Has S (g i)
    · obtain ⟨T,p,f,a⟩ := link hs fresh h
      exact ⟨T,p,fun _ _ => f,fun _ => a⟩
    obtain ⟨T,p,f⟩ := skip
    exact ⟨T,p,f,fun k => (h k).elim⟩
  by_cases ok : A ∈ S ∧ A.c.Embeds D (Fin.castAddEmb 1) ∧
      (need → D.Fixed (Fin.castAddEmb 1)) ∧ D.topGrade ≤ K
  · let E : A.Extra x := ⟨D,ok.2.1,ok.2.2.2,fresh _ ok.1⟩
    obtain ⟨T,step,he⟩ := add hs fresh ok.1 E
    refine ⟨T,step,fun h _ => force_extra ok.1 E he (ok.2.2.1 h),
      fun _ _ _ _ => ⟨_,he,Function.Embedding.refl _,?_,?_⟩⟩
    · change D.Embeds D (Function.Embedding.refl _)
      exact ⟨by simp,by simp,by simp,fun _ => rfl⟩
    exact fun i => Fin.append_left A.pt (fun _ : Fin 1 => x) i
  obtain ⟨T,p,f⟩ := skip
  exact ⟨T,p,f,fun a b c d => (ok ⟨a,b,c,d⟩).elim⟩

private theorem complete_later (H : History w e K) {cut : Index}
    {task : Index → Task w X K}
    (often : ∀ r (i : Index), ∃ j, i < j ∧ task j = r)
    {g} (ans : ∀ i ≥ cut, Later need g (e i) (prior i (fun j _ => H.stage j))
      (H.stage i) (task i)) : Complete H.family need := by
  refine ⟨directedOn_iUnion H.mono.directed_le (fun i => (H.step i).good.dir),
    mem_iUnion.mpr ⟨cut,(H.step _).good.nil⟩,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨B,hb,hx⟩ := (H.step i).cover
    exact ⟨B,mem_iUnion.mpr ⟨i,hb⟩,hx⟩
  · intro A ha D emb min le
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,lt,hj⟩ := often (.inr ⟨A,D⟩) (max i cut)
    obtain ⟨ij,cj⟩ := max_lt_iff.mp lt
    have a := ans j cj.le
    rw [hj, Later] at a
    obtain ⟨B,hb,ok⟩ := a (.inr (mem_iUnion.mpr ⟨⟨i,ij⟩,hi⟩)) emb min le
    exact ⟨B,mem_iUnion.mpr ⟨j,hb⟩,ok⟩

open Reading in
private theorem determines [Infinite X] {H : History w e K} (U : Complete H.family need)
    {seed : Set X} {cut : Index} (pts : ∀ x, x ∈ seed ↔ e.symm x < cut)
    (forced : ∀ i ≥ cut, Forced (e i) (prior i (fun j _ => H.stage j)) (H.stage i)) :
    @Determines X U.structureOn U.label seed w.ξ := by
  let := U.structureOn
  apply determines_of_earlier U.lawful (fun x => (e.symm x).val)
  intro x hx
  obtain ⟨i,rfl⟩ := e.surjective x
  rw [pts,e.symm_apply_apply,not_lt] at hx
  obtain ⟨B,hb,mem,A,ha,min⟩ := forced i hx
  have b : B ∈ H.family := mem_iUnion.mpr ⟨i,hb⟩
  let C : Context w.ξ U.label := ⟨_,B.c,B.pt,U.names_node b,U.label_at b⟩
  refine ⟨C, mem, min.mono ?_⟩
  intro k hk
  apply mem_indices.mpr
  have m := mem_indices.mp hk
  rcases ha with rfl | ha
  · obtain ⟨k,_⟩ := m
    exact Fin.elim0 k
  obtain ⟨j,hj⟩ := mem_iUnion.mp ha
  rw [e.symm_apply_apply]
  exact lt_of_le_of_lt (H.bound j.val _ hj (e.symm (B.pt k)) (by simpa using m)) j.property


private theorem prior_mem {i : Index} (H : History w e K) (x : X) (lt : e.symm x < i) :
    Has (prior i (fun j _ => H.stage j)) x := by
  obtain ⟨A,h,m⟩ := (H.step (e.symm x)).cover
  exact ⟨A,.inr (mem_iUnion.mpr ⟨⟨_,lt⟩,h⟩),by simpa using m⟩

/-- Every point is prescribed as an earlier partner cofinally often.
The remaining partner choices encode an arbitrary subset. Any isomorphism
between two outputs fixes every point and preserves the subset. -/
theorem coded_above [Infinite X] (w : Height) (e : Index ≃ X) (need : Prop)
    (F : Chart (Fin 1) w.ξ) (bound : F.topGrade ≤ K)
    {n} (D : Chart (Fin n) w.ξ) (pos : 0 < n) (d : D.topGrade ≤ K) :
    ∃ (H : Set X → History w e K) (U : ∀ s, Complete (H s).family need),
      (need → ∀ s, @Reading.HasKey X (U s).structureOn w.ξ (U s).label (.inl ⟨n,D⟩)) ∧
      ∀ (s t : Set X) (f : @FirstOrder.Language.Equiv chartLanguage X X
        (U s).structureOn (U t).structureOn), s = t ∧ ∀ x, f x = x := by
  classical
  obtain ⟨A,p,init,emb,pts,feas,prefixOk⟩ := start e F bound D d
  obtain ⟨task,often⟩ := schedule_exists w e K
  obtain ⟨g,all,sep⟩ := exists_selector e
  let rule (s : Set X) : Rule w X K := fun i S T =>
    if i < slot n then init i S T
    else (need → (∃ y, Has S y) → Forced (e i) S T) ∧ Later need (g s) (e i) S T (task i)
  have run (s : Set X) : Feasible e (rule s) := by
    intro i S h fresh
    unfold rule
    split_ifs
    · exact feas i S h fresh
    exact run_later F bound need _ _ S h fresh (task i)
  choose H ans using fun s => build_steps e (rule s) (run s)
  have late (s : Set X) (i : Index) (hi : slot n ≤ i) :
      (need → Forced (e i) (prior i (fun j _ => (H s).stage j)) ((H s).stage i)) ∧
      Later need (g s) (e i) (prior i (fun j _ => (H s).stage j)) ((H s).stage i) (task i) := by
    have a := ans s i
    simp only [rule,hi.not_gt,ite_false] at a
    have lt : slot 0 < slot n := by
      change ((0 : ℕ) : Ordinal) < n
      exact Nat.cast_lt.mpr pos
    exact ⟨fun h => a.1 h ⟨e (slot 0),prior_mem (H s) _ (by simpa using lt.trans_le hi)⟩,a.2⟩
  let U (s) := complete_later (H s) often (fun i hi => (late s i hi).2)
  refine ⟨H,U,?_,?_⟩
  · intro req s
    have ha : A ∈ (H s).family := mem_iUnion.mpr ⟨slot n, ((H s).step _).inc
      (prefixOk (H s) (fun i lt => by simpa [rule,lt] using ans s i))⟩
    let := (U s).structureOn
    have occ : Reading.Occurs (U s).label A.c A.pt := ⟨(U s).names_node ha,(U s).label_at ha⟩
    have det := determines (U s) pts (fun i hi => (late s i hi).1 req)
    refine ⟨_,occ.pull (U s).lawful (Embeds.inverse p emb),det.larger ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,by simp⟩
  intro s t f
  have map (b : Index) : f (g s b) = g t b := by
    apply partners (U s) (U t) f
    intro i
    obtain ⟨j,lt,hj⟩ := often (.inl b) (max (max i (slot n)) (max (e.symm (g s b)) (e.symm (g t b))))
    obtain ⟨⟨ij,nj⟩,sj,tj⟩ := (and_congr max_lt_iff max_lt_iff).mp (max_lt_iff.mp lt)
    have mark (r : Set X) (h : e.symm (g r b) < j) :
        Paired ((H r).stage j) (g r b) (e j) := by
      have a := (late r j nj.le).2
      rw [hj, Later] at a
      exact a (prior_mem _ _ h)
    exact ⟨j,ij,mark s sj,mark t tj⟩
  have fixed (x : X) : f x = x := by
    obtain ⟨b,hb⟩ := all x
    simpa only [hb] using map b
  exact ⟨sep s t (funext fun b => (fixed _).symm.trans (map b)),fixed⟩

end VCSimpler.UncountableModel.Tower
