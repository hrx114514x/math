import Suite.PPTProductZerosAppendixKrylovExactPoly

open Polynomial Set
open scoped BigOperators
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 700000

private theorem appendix_horner_degree_int (p : List ℤ) :
    (pencilAppendixEval (X : Polynomial ℤ) p).natDegree ≤ p.length-1 := by
  induction p with
  | nil => simp [pencilAppendixEval]
  | cons c cs ih =>
    cases cs with
    | nil => simp [pencilAppendixEval]
    | cons d ds =>
      simp only [pencilAppendixEval, List.length_cons] at ih ⊢
      apply natDegree_add_le_of_degree_le (by simp)
      have h := natDegree_mul_le_of_le (p:=(X : Polynomial ℤ)) (m:=1)
        (by simp) ih
      simpa [Nat.add_comm] using h

theorem pencil_appendix_poly_degree_and_monic :
    pencilAppendixPoly.natDegree = 15 ∧ pencilAppendixPoly.Monic := by
  have c : pencilAppendixPoly.coeff 15 = 1 := by
    unfold pencilAppendixPoly pencilAppendixCoefficients
    simp [pencilAppendixEval, coeff_X_mul]
  have upper : pencilAppendixPoly.natDegree ≤ 15 := appendix_horner_degree_int _
  have hd : pencilAppendixPoly.natDegree = 15 :=
    le_antisymm upper (le_natDegree_of_ne_zero (c ▸ one_ne_zero))
  refine ⟨hd, ?_⟩
  change pencilAppendixPoly.coeff pencilAppendixPoly.natDegree = 1
  rwa [hd]

def pencilAppendixRealPoly : Polynomial ℝ := pencilAppendixPoly.map (Int.castRingHom ℝ)

private theorem appendix_horner_eval_cast (t : ℝ) (p : List ℤ) :
    eval₂ (Int.castRingHom ℝ) t (pencilAppendixEval (X : Polynomial ℤ) p) =
      pencilAppendixEval t p := by
  induction p with
  | nil => simp [pencilAppendixEval]
  | cons c cs ih =>
    simp [pencilAppendixEval, ih]
    change (eval₂RingHom (Int.castRingHom ℝ) t) (c : Polynomial ℤ) = (c:ℝ)
    exact map_intCast _ _

theorem pencil_appendix_real_eval (t : ℝ) :
    pencilAppendixRealPoly.eval t = pencilAppendixEval t pencilAppendixCoefficients := by
  rw [pencilAppendixRealPoly,eval_map]
  exact appendix_horner_eval_cast _ _

theorem pencil_appendix_determinant_polynomial_real_eval (t : ℝ) :
    (pencilAppendixKPoly.det.map (Int.castRingHom ℝ)).eval t =
      (pencilAppendixKrylovVandermonde : ℝ) * pencilAppendixRealPoly.eval t := by
  rw [pencil_appendix_exact_krylov_polynomial]
  simp [pencilAppendixRealPoly]

private theorem appendix_intervals_order (i j : Fin 15) (h : i < j) :
    pencilAppendixBreakpoints i.succ ≤ pencilAppendixBreakpoints j.castSucc :=
  (show ∀ i j : Fin 15, i < j →
    pencilAppendixBreakpoints i.succ ≤ pencilAppendixBreakpoints j.castSucc from by native_decide) i j h

theorem pencil_appendix_exactly_fifteen_simple_real_roots :
    ∃ r : Fin 15 → ℝ, StrictMono r ∧
      (∀ i, r i ∈ Ioo (pencilAppendixBreakpoints i.castSucc : ℝ)
        (pencilAppendixBreakpoints i.succ : ℝ)) ∧
      (∀ i, pencilAppendixRealPoly.rootMultiplicity (r i) = 1) ∧
      ∀ t : ℝ, pencilAppendixRealPoly.eval t = 0 ↔ ∃ i, r i = t := by
  classical
  choose r hr hz using pencil_appendix_real_roots_in_all_reported_intervals
  have mono : StrictMono r := by
    intro i j h
    have o : (pencilAppendixBreakpoints i.succ : ℝ) ≤ (pencilAppendixBreakpoints j.castSucc : ℝ) := by
      exact_mod_cast appendix_intervals_order i j h
    exact (hr i).2.trans_le (o.trans (hr j).1.le)
  let P := pencilAppendixRealPoly
  have PM : P.Monic := pencil_appendix_poly_degree_and_monic.2.map _
  have pn : P ≠ 0 := PM.ne_zero
  have pd : P.natDegree = 15 := by
    exact (pencil_appendix_poly_degree_and_monic.2.natDegree_map _).trans
      pencil_appendix_poly_degree_and_monic.1
  let S := P.roots.toFinset
  let f : Fin 15 → S := fun i => ⟨r i, Multiset.mem_toFinset.mpr
    ((mem_roots pn).mpr ((pencil_appendix_real_eval _).trans (hz i)))⟩
  have fi : Function.Injective f := fun _ _ h => mono.injective (congrArg Subtype.val h)
  have c1 : 15 ≤ S.card := by simpa using Fintype.card_le_of_injective f fi
  have c2 : S.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have c3 : P.roots.card ≤ 15 := (card_roots' P).trans pd.le
  have cn : S.card = P.roots.card := by omega
  have nd : P.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp cn
  have fs : Function.Surjective f := by
    exact ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fi, by simpa using (show S.card = 15 by omega).symm⟩).2
  refine ⟨r,mono,hr,fun i=>?_,fun t=>?_⟩
  · change P.rootMultiplicity (r i) = 1
    rw [← count_roots P]
    have low : 0 < P.roots.count (r i) :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (f i).property)
    have up := Multiset.nodup_iff_count_le_one.mp nd (r i)
    omega
  · constructor
    · intro h
      let ti : S := ⟨t,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr h)⟩
      obtain ⟨i,hi⟩ := fs ti
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (pencil_appendix_real_eval _).trans (hz i)

def pencilAppendixComplexPoly : Polynomial ℂ := pencilAppendixRealPoly.map Complex.ofRealHom

theorem pencil_appendix_no_additional_complex_roots :
    ∃ r : Fin 15 → ℝ, StrictMono r ∧
      (∀ i, r i ∈ Ioo (pencilAppendixBreakpoints i.castSucc : ℝ)
        (pencilAppendixBreakpoints i.succ : ℝ)) ∧
      (∀ i, pencilAppendixComplexPoly.rootMultiplicity (r i : ℂ) = 1) ∧
      ∀ z : ℂ, pencilAppendixComplexPoly.eval z = 0 ↔ ∃ i, (r i : ℂ) = z := by
  classical
  obtain ⟨r,mono,hr,hm,hex⟩ := pencil_appendix_exactly_fifteen_simple_real_roots
  let Q := pencilAppendixComplexPoly
  have QM : Q.Monic := (pencil_appendix_poly_degree_and_monic.2.map _).map _
  have qn : Q ≠ 0 := QM.ne_zero
  have qd : Q.natDegree = 15 :=
    ((pencil_appendix_poly_degree_and_monic.2.map (Int.castRingHom ℝ)).natDegree_map
      Complex.ofRealHom).trans ((pencil_appendix_poly_degree_and_monic.2.natDegree_map _).trans
        pencil_appendix_poly_degree_and_monic.1)
  have hμ (i : Fin 15) : Q.rootMultiplicity (r i : ℂ) = 1 :=
    (eq_rootMultiplicity_map (p := pencilAppendixRealPoly) (f := Complex.ofRealHom)
      Complex.ofReal_injective (r i)).symm.trans (hm i)
  let S := Q.roots.toFinset
  let f : Fin 15 → S := fun i => ⟨(r i : ℂ), Multiset.mem_toFinset.mpr
    (Multiset.count_pos.mp (by rw [count_roots, hμ]; decide))⟩
  have fi : Function.Injective f := fun _ _ h =>
    mono.injective (Complex.ofReal_injective (congrArg Subtype.val h))
  have c1 : 15 ≤ S.card := by simpa using Fintype.card_le_of_injective f fi
  have c2 : S.card ≤ Q.roots.card := Multiset.toFinset_card_le _
  have c3 : Q.roots.card ≤ 15 := (card_roots' Q).trans qd.le
  have fs := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fi, by simpa using (show S.card = 15 by omega).symm⟩).2
  refine ⟨r,mono,hr,hμ,fun z=>?_⟩
  constructor
  · intro h
    let zi : S := ⟨z,Multiset.mem_toFinset.mpr ((mem_roots qn).mpr h)⟩
    obtain ⟨i,hi⟩ := fs zi
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (mem_roots qn).mp (Multiset.mem_toFinset.mp (f i).property)

theorem pencil_appendix_real_determinant_same_simple_roots (t : ℝ) :
    (pencilAppendixKPoly.det.map (Int.castRingHom ℝ)).rootMultiplicity t =
      pencilAppendixRealPoly.rootMultiplicity t := by
  have nz : pencilAppendixKrylovVandermonde ≠ 0 := by native_decide
  have nzc : (pencilAppendixKrylovVandermonde : ℝ) ≠ 0 := by exact_mod_cast nz
  have n : C (pencilAppendixKrylovVandermonde : ℝ) * pencilAppendixRealPoly ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr nzc) ((pencil_appendix_poly_degree_and_monic.2.map _).ne_zero)
  have eq : pencilAppendixKPoly.det.map (Int.castRingHom ℝ) =
      C (pencilAppendixKrylovVandermonde : ℝ) * pencilAppendixRealPoly := by
    rw [pencil_appendix_exact_krylov_polynomial]
    simp [pencilAppendixRealPoly]
  rw [eq, rootMultiplicity_mul n, rootMultiplicity_C, zero_add]

#print axioms pencil_appendix_no_additional_complex_roots
#print axioms pencil_appendix_real_determinant_same_simple_roots

#print axioms pencil_appendix_poly_degree_and_monic
#print axioms pencil_appendix_exactly_fifteen_simple_real_roots
end
end LeanSuite.PPTSlot

