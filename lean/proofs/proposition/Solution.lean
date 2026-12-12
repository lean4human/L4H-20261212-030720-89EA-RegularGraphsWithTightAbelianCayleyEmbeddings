import Target

open Finset
open scoped BigOperators

-- Counting across the induced copy forces every outside vertex to have all its neighbors inside.
private theorem TightCayley.outside_neighbors {n N k : ℕ} [NeZero N]
    (G : SimpleGraph (Fin n)) (S : Set (Fin N)) (e : Fin n ↪ Fin N)
    (hreg : ∀ v : Fin n, Nat.card {w : Fin n // G.Adj v w} = k)
    (hrev : ∀ s, s ∈ S ↔ -s ∈ S)
    (hAdj : ∀ u v, G.Adj u v ↔ e u - e v ∈ S)
    (hcount : (N - n) * Nat.card ↥S = n * (Nat.card ↥S - k)) :
    ∀ (x : Fin N), x ∉ Set.range e → ∀ y, x - y ∈ S → y ∈ Set.range e := by
  classical
  let U : Finset (Fin N) := univ.map e
  let W : Finset (Fin N) := univ \ U
  let R (x y : Fin N) : Prop := x - y ∈ S
  let A (x : Fin N) := univ.filter (R x)
  have hU (x : Fin N) : x ∈ U ↔ x ∈ Set.range e := by simp [U]
  have hW (x : Fin N) : x ∈ W ↔ x ∉ U := by simp [W]
  have hUcard : U.card = n := by simp [U]
  have hWcard : W.card = N - n := by simp [W, card_sdiff_of_subset (subset_univ U), hUcard]
  have hsym (x y : Fin N) : R x y ↔ R y x := by
    change x - y ∈ S ↔ y - x ∈ S
    rw [← neg_sub (a := x) (b := y)]
    exact hrev _
  have hA (x : Fin N) : (A x).card = Nat.card ↥S := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
        { toFun := fun y => ⟨x - y, (mem_filter.mp y.property).2⟩
          invFun := fun z => ⟨x - z, mem_filter.mpr ⟨mem_univ _, by
            change x - (x - (z : Fin N)) ∈ S
            rw [sub_sub_cancel]; exact z.property⟩⟩
          left_inv := fun y => Subtype.ext (sub_sub_cancel _ _)
          right_inv := fun z => Subtype.ext (sub_sub_cancel _ _) }
  have hInside (v : Fin n) : ((A (e v)) ∩ U).card = k := by
    rw [← Fintype.card_coe, ← hreg v]
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective
      (fun w : {w : Fin n // G.Adj v w} =>
        (⟨e w, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hAdj v w).mp w.property⟩,
          (hU _).mpr ⟨w, rfl⟩⟩⟩ : ↥(A (e v) ∩ U))) ?_).symm
    constructor
    · intro a b hab
      exact Subtype.ext (e.injective (congrArg Subtype.val hab))
    · intro x
      obtain ⟨w, hw⟩ := (hU _).mp (mem_inter.mp x.property).2
      have h := (mem_filter.mp (mem_inter.mp x.property).1).2
      rw [← hw] at h
      exact ⟨⟨w, (hAdj v w).mpr h⟩, Subtype.ext hw⟩
  have hCross (x : Fin N) (hx : x ∈ U) : (W.bipartiteAbove R x).card = Nat.card ↥S - k := by
    obtain ⟨v, rfl⟩ := (hU _).mp hx
    have heq : W.bipartiteAbove R (e v) = A (e v) \ U := by
      ext y
      simp only [Finset.bipartiteAbove, mem_filter, hW, mem_sdiff, A, mem_univ, true_and]
      exact and_comm
    rw [heq]
    have h := card_sdiff_add_card_inter (A (e v)) U
    rw [hA, hInside] at h
    omega
  have hBelow (x : Fin N) : U.bipartiteBelow R x = A x ∩ U := by
    ext y
    simp only [Finset.bipartiteBelow, mem_filter, mem_inter, A, mem_univ, true_and]
    rw [hsym y x]
    exact and_comm
  have hSum : (∑ x ∈ W, (A x ∩ U).card) = W.card * Nat.card ↥S := by
    have hh := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := U) (t := W)
    simp only [hBelow] at hh
    rw [← hh]
    rw [sum_const_nat hCross, hWcard, hUcard, hcount]
  have hle (x : Fin N) : (A x ∩ U).card ≤ Nat.card ↥S := by
    rw [← hA x]
    exact card_le_card inter_subset_left
  have hFull (x : Fin N) (hx : x ∈ W) : A x ∩ U = A x := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [hA]
    by_contra! hstrict
    exact (ne_of_lt (sum_lt_sum (fun y _ => hle y) ⟨x, hx, hstrict⟩))
      (hSum.trans (sum_const_nat (fun _ _ => rfl)).symm)
  intro x hx y hy
  have hw := (hW x).mpr ((hU x).not.mpr hx)
  exact (hU y).mp (mem_inter.mp
    (show y ∈ A x ∩ U by rw [hFull x hw]; exact mem_filter.mpr ⟨mem_univ _, hy⟩)).2

-- A connected four-regular graph induced in the group of order twelve.
private def TightCayley.labels : Fin 10 → ZMod 2 × ZMod 6 :=
  ![(0, 1), (0, 2), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5)]

private def TightCayley.connections : Finset (ZMod 2 × ZMod 6) :=
  {(0, 2), (0, 4), (1, 2), (1, 3), (1, 4)}

private def TightCayley.graph : SimpleGraph (Fin 10) where
  Adj u v := TightCayley.labels u - TightCayley.labels v ∈ TightCayley.connections
  symm := by
    constructor
    intro u v
    exact (show ∀ (a b : Fin 10), TightCayley.labels a - TightCayley.labels b ∈
      TightCayley.connections → TightCayley.labels b - TightCayley.labels a ∈
      TightCayley.connections by decide) u v
  loopless := by
    constructor
    intro u
    exact (show ∀ (a : Fin 10), TightCayley.labels a - TightCayley.labels a ∉
      TightCayley.connections by decide) u

private instance : DecidableRel TightCayley.graph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ TightCayley.connections))

private theorem TightCayley.regular :
    ∀ v : Fin 10, Nat.card {w : Fin 10 // TightCayley.graph.Adj v w} = 4 := by
  intro v
  rw [Nat.card_eq_fintype_card]
  exact (show ∀ u : Fin 10, Fintype.card {w : Fin 10 // TightCayley.graph.Adj u w} = 4 by decide) v

private theorem TightCayley.connected : TightCayley.graph.Connected := by
  have hroot : ∀ v : Fin 10, TightCayley.graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show TightCayley.graph.Adj 0 8 by decide).reachable.trans
        (show TightCayley.graph.Adj 8 1 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 3 by decide).reachable.trans
        ((show TightCayley.graph.Adj 3 6 by decide).reachable.trans
          (show TightCayley.graph.Adj 6 2 by decide).reachable)
    · exact (show TightCayley.graph.Adj 0 3 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 8 by decide).reachable.trans
        (show TightCayley.graph.Adj 8 4 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 3 by decide).reachable.trans
        (show TightCayley.graph.Adj 3 5 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 3 by decide).reachable.trans
        (show TightCayley.graph.Adj 3 6 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 7 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 8 by decide).reachable
    · exact (show TightCayley.graph.Adj 0 9 by decide).reachable
  exact ⟨(fun u v => (hroot u).symm.trans (hroot v) : TightCayley.graph.Preconnected)⟩

private def TightCayley.coord (v : Fin 10) : ZMod 12 →+ ZMod 2 × ZMod 6 :=
  ZMod.lift 12 ⟨zmultiplesHom _ (TightCayley.labels v), by
    have hh := addOrderOf_dvd_natCard (TightCayley.labels v)
    have hcard : Nat.card (ZMod 2 × ZMod 6) = 12 := by
      simp
    rw [hcard] at hh
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp hh
    change (12 : ℤ) • TightCayley.labels v = 0
    exact hz⟩

private def TightCayley.labelHom : (Fin 10 → ZMod 12) →+ ZMod 2 × ZMod 6 where
  toFun x := ∑ v, TightCayley.coord v (x v)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, sum_add_distrib]

private theorem TightCayley.map_basis (v : Fin 10) :
    TightCayley.labelHom (ekVertexVector 10 12 v) = TightCayley.labels v := by
  change (∑ u, TightCayley.coord u (ekVertexVector 10 12 v u)) = _
  simp only [ekVertexVector, apply_ite, map_zero, sum_ite_eq', mem_univ, ite_true]
  unfold TightCayley.coord
  rw [show (1 : ZMod 12) = ((1 : ℤ) : ZMod 12) by simp, ZMod.lift_coe]
  exact one_zsmul _

private theorem TightCayley.quotient : ekQuotientCriterion TightCayley.graph 4 := by
  let f := TightCayley.labelHom
  have hf (v : Fin 10) : f (ekVertexVector 10 12 v) = TightCayley.labels v :=
    TightCayley.map_basis v
  have hsurj : Function.Surjective f := by
    have hcoeff : ∀ z : ZMod 2 × ZMod 6,
        ∃ a b : ZMod 12, TightCayley.coord 4 a + TightCayley.coord 0 b = z := by decide
    intro z
    obtain ⟨a,b,hab⟩ := hcoeff z
    let x (u : Fin 10) := if u = 4 then a else if u = 0 then b else 0
    refine ⟨x, ?_⟩
    change (∑ u, TightCayley.coord u (x u)) = z
    rw [← hab]
    simp [x, Fin.sum_univ_succ, add_comm]
  let E := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
  have hdif (u v : Fin 10) : E (ekDifference f.ker u v) =
      TightCayley.labels u - TightCayley.labels v := by
    change f (ekVertexVector 10 12 u - ekVertexVector 10 12 v) = _
    rw [map_sub, hf, hf]
  have hmem (q : (Fin 10 → ZMod 12) ⧸ f.ker) :
      q ∈ ekEdgeClasses TightCayley.graph f.ker ↔ E q ∈ TightCayley.connections := by
    constructor
    · rintro ⟨u,v,huv,rfl⟩
      rw [hdif]
      exact huv
    · intro hq
      have hreal : ∀ s : ZMod 2 × ZMod 6, s ∈ TightCayley.connections →
          ∃ u v : Fin 10, TightCayley.labels u - TightCayley.labels v = s := by decide
      obtain ⟨u,v,heq⟩ := hreal (E q) hq
      exact ⟨u,v,show TightCayley.labels u - TightCayley.labels v ∈ TightCayley.connections
        by rw [heq]; exact hq, E.injective ((hdif u v).trans heq)⟩
  refine ⟨12, 5, f.ker, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact (Nat.card_congr E.toEquiv).trans (by simp)
  · intro u v huv h
    have hinj : ∀ x y : Fin 10, TightCayley.labels x = TightCayley.labels y → x = y := by decide
    apply huv
    apply hinj
    apply sub_eq_zero.mp
    rw [← hdif, h, map_zero]
  · intro u v hno hm
    apply hno
    have := (hmem _).mp hm
    rwa [hdif] at this
  · exact (Nat.card_congr (E.toEquiv.subtypeEquiv
      (q := (↑TightCayley.connections : Set _)) hmem)).trans (by
        change Nat.card ↥TightCayley.connections = 5
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        decide)

private def TightCayley.triangleCount {α : Type*} (U : Finset α) (R : α → α → Prop)
    [DecidableRel R] : ℕ :=
  ∑ x ∈ U, ∑ y ∈ U, if R x y then (U.filter (fun z => R y z ∧ R z x)).card else 0

private theorem TightCayley.triangleCount_eq {α : Type*} (U : Finset α)
    (R : α → α → Prop) [DecidableRel R] :
    TightCayley.triangleCount U R =
      ((U ×ˢ U ×ˢ U).filter fun p => R p.1 p.2.1 ∧ R p.2.1 p.2.2 ∧ R p.2.2 p.1).card := by
  simp only [TightCayley.triangleCount, card_filter, sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : R x y <;> simp [h]

private def TightCayley.half (N : ℕ) : Finset (Fin N) :=
  univ.filter (fun a => 0 < a.val ∧ a.val ≤ N / 2)

-- Each symmetric connection set is determined by its representatives in the first half.
private def TightCayley.representatives (N : ℕ) : List (Fin N) :=
  (List.finRange N).filter (fun x => decide (0 < x.val ∧ x.val ≤ N / 2))

private def TightCayley.connectionList (N : ℕ) (S : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun x => decide (x ∈ S ∨ -x ∈ S))

private def TightCayley.outsidePool (N : ℕ) (S : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter (fun x => decide (x.val ≠ 0 ∧ x ∉ S))

private def TightCayley.compatible {N : ℕ} (S W : List (Fin N)) : Bool :=
  W.all fun x => W.all fun y => decide (x - y ∉ S)

private def TightCayley.checkOutside {N : ℕ} (S W : List (Fin N)) : Bool :=
  let U := (List.finRange N).filter (fun x => decide (x ∉ W))
  let R (x y : Fin N) : Prop := x - y ∈ S
  if TightCayley.compatible S W && U.all (fun x => (U.filter (fun y => decide (R x y))).length == 4)
  then !(TightCayley.triangleCount U.toFinset (fun x y => x - y ∈ S.toFinset) == 48)
  else true

private def TightCayley.checkConnections (N d : ℕ) [NeZero N] (T : List (Fin N)) : Bool :=
  let S := TightCayley.connectionList N T
  if S.length = d then
    ((TightCayley.outsidePool N S).sublistsLen (N - 11)).all
      (fun W => TightCayley.checkOutside S (0 :: W))
  else true

private def TightCayley.certify (N d : ℕ) [NeZero N] : Bool :=
  (TightCayley.representatives N).sublists.all (TightCayley.checkConnections N d)

private theorem TightCayley.list_of_finset {N : ℕ} (A : Finset (Fin N))
    (l : List (Fin N)) (hn : l.Nodup) (hA : ∀ a ∈ A, a ∈ l) :
    ∃ t : List (Fin N), List.Sublist t l ∧ t.Nodup ∧ t.toFinset = A := by
  let t := l.filter (fun a => decide (a ∈ A))
  refine ⟨t, List.filter_sublist, List.filter_sublist.nodup hn, ?_⟩
  ext x
  simp only [t, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hx => ⟨hA _ hx,hx⟩⟩

private theorem TightCayley.list_checked {N d : ℕ} [NeZero N]
    (hN : 10 < N) (hcheck : TightCayley.certify N d = true)
    (S W : Finset (Fin N)) (hs : S.card = d) (hz : 0 ∉ S)
    (hneg : ∀ x : Fin N, x ∈ S ↔ -x ∈ S)
    (hw : W.card = N - 10) (hw0 : 0 ∈ W)
    (hWi : ∀ x ∈ W, ∀ y ∈ W, x - y ∉ S)
    (hreg : ∀ x ∈ (univ \ W), (((univ \ W) : Finset (Fin N)).filter fun y => x - y ∈ S).card = 4) :
    TightCayley.triangleCount (univ \ W) (fun x y => x - y ∈ S) ≠ 48 := by
  let A := S ∩ TightCayley.half N
  have hAn (x : Fin N) : x ∈ TightCayley.representatives N ↔ x ∈ TightCayley.half N := by
    simp [TightCayley.representatives, TightCayley.half]
  obtain ⟨t, ht, _, htA⟩ := TightCayley.list_of_finset A (TightCayley.representatives N)
    ((List.nodup_finRange N).filter _) (fun x hx => (hAn x).mpr (mem_inter.mp hx).2)
  have he (x : Fin N) : x ∈ t ↔ x ∈ A := by rw [← List.mem_toFinset, htA]
  let c := TightCayley.connectionList N t
  have hc (x : Fin N) : x ∈ c ↔ x ∈ S := by
    simp only [c, TightCayley.connectionList, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, he, A, mem_inter]
    constructor
    · exact fun h => h.elim And.left (fun h' => (hneg x).mpr h'.1)
    · intro hx
      by_cases hh : x ∈ TightCayley.half N
      · exact Or.inl ⟨hx,hh⟩
      · refine Or.inr ⟨(hneg x).mp hx, ?_⟩
        have hxpos : 0 < x.val := by
          by_contra! hp
          exact hz ((Fin.ext (by simpa using hp) : x = 0) ▸ hx)
        simp only [TightCayley.half, mem_filter, mem_univ, true_and, hxpos] at hh
        simp only [TightCayley.half, mem_filter, mem_univ, true_and, Fin.neg_def]
        rw [Nat.mod_eq_of_lt (show N - x.val < N by omega)]
        have hhx := x.isLt
        omega
  have hcset : c.toFinset = S := by ext x; exact List.mem_toFinset.trans (hc x)
  have hclen : c.length = d := by
    have hcn : c.Nodup := (List.nodup_finRange N).filter _
    rw [← hs, ← hcset, List.toFinset_card_of_nodup hcn]
  have htcheck := List.all_eq_true.mp hcheck t (List.mem_sublists.mpr ht)
  change TightCayley.checkConnections N d t = true at htcheck
  simp only [TightCayley.checkConnections, ← show c = TightCayley.connectionList N t from rfl,
    hclen, ite_true] at htcheck
  let B := W.erase 0
  obtain ⟨w, hsub, hnw, hwB⟩ := TightCayley.list_of_finset B (TightCayley.outsidePool N c)
    ((List.nodup_finRange N).filter _) (fun x hx => by
      have hx' := mem_erase.mp hx
      simp only [TightCayley.outsidePool, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, hc]
      exact ⟨fun h => hx'.1 (Fin.ext (by simpa using h)), fun h => hWi x hx'.2 0 hw0
        (by simpa using h)⟩)
  have hwlen : w.length = N - 11 := by
    rw [← List.toFinset_card_of_nodup hnw, hwB, card_erase_of_mem hw0, hw]
    omega
  have hwcheck := List.all_eq_true.mp htcheck w (List.mem_sublistsLen.mpr ⟨hsub,hwlen⟩)
  have hwset : (0 :: w).toFinset = W := by simp [hwB, B, hw0]
  have hwmem (x : Fin N) : x ∈ (0 :: w) ↔ x ∈ W := by rw [← List.mem_toFinset, hwset]
  let u := (List.finRange N).filter (fun x => decide (x ∉ (0 :: w)))
  have humem (x : Fin N) : x ∈ u ↔ x ∈ (univ \ W) := by simp [u, hwmem]
  have huf : u.toFinset = univ \ W := by ext x; exact List.mem_toFinset.trans (humem x)
  have hcompat : TightCayley.compatible c (0 :: w) = true := by
    unfold TightCayley.compatible
    simp only [List.all_eq_true, decide_eq_true_eq, hc, hwmem]
    exact hWi
  have hdeg : u.all (fun x => (u.filter (fun y => decide (x - y ∈ c))).length == 4) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply beq_iff_eq.mpr
    have hn : u.Nodup := (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter, huf]
    simpa only [decide_eq_true_eq, hc] using hreg x ((humem x).mp hx)
  change TightCayley.checkOutside c (0 :: w) = true at hwcheck
  change (if TightCayley.compatible c (0 :: w) &&
      u.all (fun x => (u.filter (fun y => decide (x - y ∈ c))).length == 4) then
      !(TightCayley.triangleCount u.toFinset (fun x y => x - y ∈ c.toFinset) == 48)
      else true) = true at hwcheck
  simpa only [hcompat, hdeg, Bool.and_self, ite_true, huf, hcset,
    Bool.not_eq_true', beq_eq_false_iff_ne] using hwcheck

private theorem TightCayley.parameters (N d : ℕ) (hn : 10 < N) (hN : N ≤ 20)
    (hd₁ : 4 ≤ d) (hd₂ : d ≤ 10) (h : (N - 10) * d = 10 * (d - 4)) :
    (N = 12 ∧ d = 5) ∨ (N = 15 ∧ d = 8) ∨ (N = 16 ∧ d = 10) := by
  interval_cases N <;> interval_cases d <;> omega

private theorem TightCayley.all12 : TightCayley.certify 12 5 = true := by decide

private theorem TightCayley.all15 : TightCayley.certify 15 8 = true := by decide

private def TightCayley.case16 := (TightCayley.representatives 16).sublists
private theorem TightCayley.half16left :
    (TightCayley.case16.take 128).all (TightCayley.checkConnections 16 10) = true := by decide
private theorem TightCayley.half16right :
    (TightCayley.case16.drop 128).all (TightCayley.checkConnections 16 10) = true := by decide
private theorem TightCayley.all16 : TightCayley.certify 16 10 = true := by
  change TightCayley.case16.all _ = true
  rw [← List.take_append_drop 128 TightCayley.case16, List.all_append,
    TightCayley.half16left, TightCayley.half16right]
  rfl

private theorem TightCayley.certifiedCases (N d : ℕ) [NeZero N]
    (h : (N = 12 ∧ d = 5) ∨ (N = 15 ∧ d = 8) ∨ (N = 16 ∧ d = 10)) :
    TightCayley.certify N d = true := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact TightCayley.all12
  · exact TightCayley.all15
  · exact TightCayley.all16

-- The frozen host uses the cyclic subtraction and negation on Fin N.
private theorem TightCayley.noHost : ¬ ekTightAbelianHost TightCayley.graph 4 := by
  classical
  rintro ⟨N, group, S, original, hproper, hgroupzero, hneg, hAdj, hcount⟩
  clear hgroupzero
  clear group
  let _ : NeZero N := ⟨by omega⟩
  let _ : AddCommGroup (Fin N) := Fin.addCommGroup N
  have hzero : (0 : Fin N) ∉ S := by
    intro hz
    have hh := (hAdj 0 0).mpr
    apply TightCayley.graph.irrefl
    apply hh
    rw [show original 0 - original 0 = (0 : Fin N) from sub_self (original 0)]
    exact hz
  obtain ⟨a, ha⟩ : ∃ a : Fin N, a ∉ Set.range original := by
    by_contra! hall
    have hsurj : Function.Surjective original := fun a => hall a
    have hc := Fintype.card_congr (Equiv.ofBijective original ⟨original.injective, hsurj⟩)
    simp only [Fintype.card_fin] at hc
    omega
  let e : Fin 10 ↪ Fin N := ⟨fun v => original v - a, fun u v h =>
    original.injective (sub_left_injective (b := a)
      (show original u - a = original v - a from h))⟩
  have hedges (u v : Fin 10) : TightCayley.graph.Adj u v ↔ e u - e v ∈ S := by
    change TightCayley.graph.Adj u v ↔ original u - a - (original v - a) ∈ S
    have heq : original u - a - (original v - a) = original u - original v := by abel
    rw [heq, hAdj]
  have hzeroout : (0 : Fin N) ∉ Set.range e := by
    rintro ⟨v, hv⟩
    apply ha
    exact ⟨v, sub_eq_zero.mp (show original v - a = 0 from hv)⟩
  have outside := TightCayley.outside_neighbors TightCayley.graph S e
    TightCayley.regular hneg hedges hcount
  let U : Finset (Fin N) := univ.map e
  let W : Finset (Fin N) := univ \ U
  let T : Finset (Fin N) := S.toFinite.toFinset
  let d := Nat.card ↥S
  have hU (x : Fin N) : x ∈ U ↔ x ∈ Set.range e := by simp [U]
  have hT (x : Fin N) : x ∈ T ↔ x ∈ S := Set.Finite.mem_toFinset _
  have hUcard : U.card = 10 := by simp [U]
  have hWcard : W.card = N - 10 := by simp [W, card_sdiff_of_subset (subset_univ U), hUcard]
  have hcomp : univ \ W = U := by ext x; simp [W]
  have hTcard : T.card = d := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x => ⟨x, (hT _).mp x.property⟩
        invFun := fun x => ⟨x, (hT _).mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdn : d ≤ 10 := by
    rw [← hUcard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective
      (fun s : ↥S => (⟨-(s : Fin N), (hU _).mpr
        (outside 0 hzeroout _ (by simpa using s.property))⟩ : ↥U))
      (by intro x y h; exact Subtype.ext (neg_injective (congrArg Subtype.val h)))
  have hkd : 4 ≤ d := by
    have hsub := Nat.card_le_card_of_injective
      (fun v : {w : Fin 10 // TightCayley.graph.Adj 0 w} =>
        (⟨e 0 - e v, (hedges _ _).mp v.property⟩ : ↥S))
      (by intro x y h; exact Subtype.ext (e.injective (sub_right_injective (congrArg Subtype.val h))))
    rwa [TightCayley.regular] at hsub
  change (N - 10) * d = 10 * (d - 4) at hcount
  have hdpos : 0 < d := by omega
  have hnle : N ≤ 20 := by
    have hprod : (N - 10) * d ≤ 10 * d :=
      hcount.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have := Nat.le_of_mul_le_mul_right hprod hdpos
    omega
  have hcases : (N = 12 ∧ d = 5) ∨ (N = 15 ∧ d = 8) ∨ (N = 16 ∧ d = 10) := by
    exact TightCayley.parameters N d hproper hnle hkd hdn hcount
  have hW0 : (0 : Fin N) ∈ W := mem_sdiff.mpr ⟨mem_univ _, (hU _).not.mpr hzeroout⟩
  have hWi (x : Fin N) (hx : x ∈ W) (y : Fin N) (hy : y ∈ W) : x - y ∉ T := by
    intro hxy
    exact (mem_sdiff.mp hy).2 ((hU _).mpr
      (outside x ((hU _).not.mp (mem_sdiff.mp hx).2) y ((hT _).mp hxy)))
  have hR (u v : Fin 10) : TightCayley.graph.Adj u v ↔ e u - e v ∈ T :=
    (hedges u v).trans (hT _).symm
  have htt := TightCayley.list_checked hproper (TightCayley.certifiedCases N d hcases) T W hTcard
    ((hT _).not.mpr hzero) (fun x => by rw [hT, hT, hneg]) hWcard hW0 hWi
  rw [hcomp] at htt
  apply htt
  · intro x hx
    obtain ⟨v, rfl⟩ := (hU _).mp hx
    rw [← TightCayley.regular v, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun w =>
      ⟨e w, mem_filter.mpr ⟨(hU _).mpr ⟨w,rfl⟩,(hR _ _).mp w.property⟩⟩) ⟨?_,?_⟩
    · intro y z heq
      exact Subtype.ext (e.injective (congrArg Subtype.val heq))
    · intro y
      obtain ⟨z, hz⟩ := (hU _).mp (mem_filter.mp y.property).1
      have hp := (mem_filter.mp y.property).2
      rw [← hz] at hp
      exact ⟨⟨z, (hR _ _).mpr hp⟩, Subtype.ext hz⟩
  · have htri : TightCayley.triangleCount (univ : Finset (Fin 10)) TightCayley.graph.Adj = 48 :=
      by decide
    rw [← htri]
    rw [TightCayley.triangleCount_eq, TightCayley.triangleCount_eq]
    symm
    refine card_bij (fun p _ => (e p.1, e p.2.1, e p.2.2)) ?_ ?_ ?_
    · rintro ⟨u,v,w⟩ huv
      simpa only [mem_filter, mem_product, mem_univ, true_and, hU, ← hR] using
        (show (e u ∈ Set.range e ∧ e v ∈ Set.range e ∧ e w ∈ Set.range e) ∧
          (TightCayley.graph.Adj u v ∧ TightCayley.graph.Adj v w ∧ TightCayley.graph.Adj w u)
          from ⟨⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩, by simpa only [mem_filter, mem_product,
            mem_univ, and_self, true_and] using huv⟩)
    · rintro ⟨u,v,w⟩ _ ⟨x,y,z⟩ _ heq
      exact Prod.ext (e.injective (congrArg Prod.fst heq))
        (Prod.ext (e.injective (congrArg (fun p => p.2.1) heq))
          (e.injective (congrArg (fun p => p.2.2) heq)))
    · rintro ⟨x,y,z⟩ h
      simp only [mem_filter, mem_product, hU] at h
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := h.1
      refine ⟨(u,v,w), ?_, rfl⟩
      simpa only [mem_filter, mem_product, mem_univ, and_self, true_and, hR] using h.2

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact TightCayley.noHost ((h 10 4 TightCayley.graph (by decide)
    TightCayley.connected TightCayley.regular).mpr TightCayley.quotient)
