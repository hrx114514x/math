import Suite.RankV10OriginalThreeD
import Suite.RankV10GradedCofactorMaps
import Suite.RankV10MinorAxisReducesToProductFunctional
import Suite.RankV10PointwiseSharedShift
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


open MvPolynomial

private theorem finset_prod_dvd_of_distinct_prime_divisors
    {I R : Type*} [CommRing R] (s : Finset I) (p : I → R) (F : R)
    (hp : ∀ i ∈ s, Prime (p i))
    (hneq : ∀ i ∈ s, ∀ j ∈ s, i≠j → ¬p i ∣ p j)
    (hd : ∀ i ∈ s, p i ∣ F) : (∏ i ∈ s,p i)∣F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, j∈insert i s := fun j hj => Finset.mem_insert_of_mem hj
    obtain ⟨q,hq⟩ := ih (fun j hj => hp j (hs j hj))
      (fun j hj k hk h => hneq j (hs j hj) k (hs k hk) h)
      (fun j hj => hd j (hs j hj))
    have hPi : Prime (p i) := hp i (Finset.mem_insert_self i s)
    have hqdiv : p i∣q := by
      have H : p i∣(∏ j ∈ s,p j)*q := hq ▸ hd i (Finset.mem_insert_self i s)
      rcases hPi.dvd_mul.mp H with h | h
      · obtain ⟨j,hj,hh⟩ := (hPi.dvd_finset_prod_iff p).mp h
        exact (hneq i (Finset.mem_insert_self i s) j (hs j hj) (fun e => hi (e.symm ▸ hj)) hh).elim
      · exact h
    obtain ⟨r,hr⟩ := hqdiv
    refine ⟨r,?_⟩
    rw [hq,hr,Finset.prod_insert hi,mul_left_comm,mul_assoc]

private theorem homogeneous_higher_degree_nonzero_does_not_divide
    {σ : Type*} {F P : MvPolynomial σ ℂ} {m n : ℕ}
    (hF : F.IsHomogeneous n) (hP : P.IsHomogeneous m) (hn : n<m) (h0 : F≠0) :
    ¬P∣F := by
  rintro ⟨R,hR⟩
  have hf := (isHomogeneous_iff_scale_all_variables _ _).mp hF
  have hp := (isHomogeneous_iff_scale_all_variables _ _).mp hP
  have H : (Polynomial.X:Polynomial (MvPolynomial σ ℂ))^n*Polynomial.C F =
      Polynomial.X^m*(Polynomial.C P*scaleAllPolyVars σ ℂ R) := by
    rw [←hf,hR,map_mul,hp,mul_assoc]
  have hn' := congrArg (fun p : Polynomial (MvPolynomial σ ℂ) => p.coeff n) H
  change (Polynomial.X^n * Polynomial.C F).coeff n =
    (Polynomial.X^m*(Polynomial.C P*scaleAllPolyVars σ ℂ R)).coeff n at hn'
  rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul',if_neg (not_le_of_gt hn)] at hn'
  simp at hn'
  exact h0 hn'

/-- Exact last degree step in the commuting-axis contradiction:
distinct prime homogeneous line divisors of all other cofactor
components force the distinguished nonzero cofactor to survive
modulo its own line, hence the corresponding actual first pencil
row vanishes on that line. -/
theorem distinct_axis_line_divisors_force_actual_pencil_row_vanish
    {σ : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hom : ∀ i j, (A i j).IsHomogeneous 1)
    (ℓ : Fin (n+1) → MvPolynomial σ ℂ)
    (prime : ∀ i, Prime (ℓ i))
    (linear : ∀ i, (ℓ i).IsHomogeneous 1)
    (distinct : ∀ i j, i≠j → ¬ℓ i ∣ ℓ j)
    (primeIdeal : ∀ i, (Ideal.span ({ℓ i}:Set (MvPolynomial σ ℂ))).IsPrime)
    (divides : ∀ i j, i≠j → ℓ i ∣ signedTallMaximalMinors A j)
    (e : Fin (n+1)) (ne : signedTallMaximalMinors A e≠0) :
    ∀ j, A e j ∈ Ideal.span ({ℓ e}:Set (MvPolynomial σ ℂ)) := by
  classical
  have hF : (signedTallMaximalMinors A e).IsHomogeneous n := by
    have hs : ((-1 : MvPolynomial σ ℂ)^(e:ℕ)).IsHomogeneous 0 := by
      simpa only [map_pow,map_neg,map_one] using
        (MvPolynomial.isHomogeneous_C (σ:=σ) ((-1:ℂ)^(e:ℕ)))
    have hD := determinant_of_homogeneous_linear_forms (A.submatrix e.succAbove id)
      (fun j k => hom (e.succAbove j) k)
    simpa only [signedTallMaximalMinors,zero_add] using hs.mul hD
  let P := Ideal.span ({ℓ e}:Set (MvPolynomial σ ℂ))
  letI : P.IsPrime := primeIdeal e
  apply cofactor_kernel_forces_distinguished_row_into_prime A P e
  · rw [Ideal.mem_span_singleton]
    intro h
    have hD := finset_prod_dvd_of_distinct_prime_divisors Finset.univ ℓ
      (signedTallMaximalMinors A e) (fun j _ => prime j)
      (fun i _ j _ => distinct i j) (fun j _ => by
        by_cases hj : j=e
        · simpa only [hj] using h
        · exact divides j e hj)
    have hP : (∏ i, ℓ i).IsHomogeneous (n+1) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        using IsHomogeneous.prod Finset.univ ℓ (fun _ => 1) (fun i _ => linear i)
    exact homogeneous_higher_degree_nonzero_does_not_divide hF hP (by omega) ne hD
  · intro j hj
    exact Ideal.mem_span_singleton.mpr (divides e j (Ne.symm hj))

#print axioms distinct_axis_line_divisors_force_actual_pencil_row_vanish

/-- A nonzero degree-one homogeneous multivariate form is prime,
so literal projective line ideals in these charts are prime ideals. -/
theorem complex_nonzero_homogeneous_one_form_prime
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ)
    (h : p.IsHomogeneous 1) (hp : p≠0) : Prime p := by
  classical
  have hConst (q : MvPolynomial σ ℂ) (hq : q.IsHomogeneous 0) (hn : q≠0) : IsUnit q := by
    have H := (isHomogeneous_iff_scale_all_variables _ _).mp hq
    have H' := congrArg (Polynomial.evalRingHom 0) H
    change Polynomial.eval 0 (scaleAllPolyVars σ ℂ q)=Polynomial.eval 0
      (Polynomial.X^0*Polynomial.C q) at H'
    rw [pow_zero,one_mul,Polynomial.eval_C] at H'
    change ((Polynomial.evalRingHom 0).comp (scaleAllPolyVars σ ℂ)) q=q at H'
    rw [scaleAllPolyVars_at_zero] at H'
    have he : MvPolynomial.C (MvPolynomial.constantCoeff q)=q := H'
    have hn' : MvPolynomial.constantCoeff q≠0 := by
      intro hz
      rw [hz,map_zero] at he
      exact hn he.symm
    rw [←he]
    exact (isUnit_iff_ne_zero.mpr hn').map MvPolynomial.C
  have hi : Irreducible p := by
    refine ⟨?_,?_⟩
    · intro hu
      obtain ⟨q,hq⟩ := IsUnit.exists_right_inv hu
      have hq0 : q≠0 := by intro H; simp [H] at hq
      have hOne : (1 : MvPolynomial σ ℂ).IsHomogeneous 0 := by
        simpa using (MvPolynomial.isHomogeneous_C (σ:=σ) (1:ℂ))
      obtain ⟨d,hd⟩ := homogeneous_of_dvd_nonzero_homogeneous (f:=1) one_ne_zero hOne
        (show q ∣ (1 : MvPolynomial σ ℂ) from ⟨p,hq.symm.trans (mul_comm p q)⟩)
      have H := (h.mul hd).totalDegree (mul_ne_zero hp hq0)
      rw [hq] at H
      simp at H
      omega
    · intro x y he
      have hxy := mul_ne_zero_iff.mp (he ▸ hp)
      obtain ⟨k,hk⟩ := homogeneous_of_dvd_nonzero_homogeneous hp h ⟨y,he⟩
      obtain ⟨l,hl⟩ := homogeneous_of_dvd_nonzero_homogeneous hp h ⟨x,he.trans (mul_comm _ _)⟩
      have hD := (hk.mul hl).totalDegree (mul_ne_zero hxy.1 hxy.2)
      rw [←he,h.totalDegree hp] at hD
      by_cases h0 : k=0
      · exact Or.inl (hConst x (h0 ▸ hk) hxy.1)
      · have h1 : l=0 := by omega
        exact Or.inr (hConst y (h1 ▸ hl) hxy.2)
  exact hi.prime

/-- Distinct actual linear zero loci disallow one line factor from
dividing another, independently of the choice of normalization. -/
theorem distinct_linear_zero_loci_exclude_divisibility
    {σ : Type*} (p q : MvPolynomial σ ℂ)
    (h : ∃ x, MvPolynomial.eval x p=0 ∧ MvPolynomial.eval x q≠0) : ¬p∣q := by
  obtain ⟨x,hp,hq⟩ := h
  rintro ⟨r,hr⟩
  exact hq (by rw [hr,map_mul,hp,zero_mul])

#print axioms complex_nonzero_homogeneous_one_form_prime
#print axioms distinct_linear_zero_loci_exclude_divisibility

end PPTRank
