import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Suite.RankV10ActualSmallRectangleDescent

open MvPolynomial
open scoped BigOperators
namespace PPTRank

noncomputable def segreMinor {I J : Type} (p : (I×I) × (J×J)) : MvPolynomial (I×J) ℂ :=
  X (p.1.1,p.2.1)*X (p.1.2,p.2.2)-X (p.1.1,p.2.2)*X (p.1.2,p.2.1)

noncomputable def segreLinear {I J : Type} [Fintype I] [Fintype J]
    (b : I×J → ℂ) : MvPolynomial (I×J) ℂ :=
  ∑ p, C (b p)*X p

noncomputable def segreZeroIdeal {I J K : Type} [Fintype I] [Fintype J]
    (L : K → I×J → ℂ) : Ideal (MvPolynomial (I×J) ℂ) :=
  Ideal.span (Set.range (@segreMinor I J) ∪ Set.range (fun k => segreLinear (L k)))

/-- The Segre equations cut out exactly the simple tensors, including
the zero tensor, without a projective dimension assertion. -/
theorem segre_minors_nonzero_solution_is_nonzero_simple_tensor
    {I J : Type} (z : I×J → ℂ) (hn : z ≠ 0)
    (hminor : ∀ p : (I×I) × (J×J), eval z (segreMinor p)=0) :
    ∃ (x : I → ℂ) (y : J → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ z = fun p => x p.1*y p.2 := by
  classical
  have hp : ∃ p, z p ≠ 0 := by
    by_contra! H
    exact hn (funext H)
  obtain ⟨⟨i₀,j₀⟩,h₀⟩ := hp
  let x (i : I) := z (i,j₀)
  let y (j : J) := z (i₀,j) / z (i₀,j₀)
  have hx : x ≠ 0 := fun h => h₀ (congrFun h i₀)
  have hy : y ≠ 0 := fun h => (div_ne_zero h₀ h₀) (congrFun h j₀)
  refine ⟨x,y,hx,hy,?_⟩
  funext p
  rcases p with ⟨i,j⟩
  have h := hminor ((i,i₀),(j,j₀))
  simp only [segreMinor,map_sub,map_mul,eval_X,sub_eq_zero] at h
  change z (i,j)=z (i,j₀)*(z (i₀,j)/z (i₀,j₀))
  rw [←mul_div_assoc]
  exact (eq_div_iff h₀).mpr h

/-- Genuine product-freeness forces the Segre cone cut by the literal
output forms to have its origin as its only common zero. -/
theorem segre_zero_locus_only_origin_of_product_free
    {I J K : Type} [Fintype I] [Fintype J]
    (L : K → I×J → ℂ)
    (hfree : ∀ (x : I → ℂ) (y : J → ℂ), x ≠ 0 → y ≠ 0 →
      ∃ k, (∑ p, L k p*(x p.1*y p.2)) ≠ 0) :
    zeroLocus (segreZeroIdeal L) = {(0 : I×J → ℂ)} := by
  classical
  ext z
  constructor
  · intro hz
    rw [Set.mem_singleton_iff]
    by_contra hn
    have hminor (p : (I×I) × (J×J)) : eval z (segreMinor p)=0 :=
      hz _ (Ideal.subset_span (Or.inl ⟨p,rfl⟩))
    obtain ⟨x,y,hx,hy,hz'⟩ := segre_minors_nonzero_solution_is_nonzero_simple_tensor z hn hminor
    obtain ⟨k,hk⟩ := hfree x y hx hy
    have h := hz _ (Ideal.subset_span (Or.inr ⟨k,rfl⟩) : segreLinear (L k) ∈ segreZeroIdeal L)
    exact hk (by simpa only [segreLinear,map_sum,map_mul,eval_C,eval_X,hz'] using h)
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    change segreZeroIdeal L ≤ RingHom.ker (eval 0)
    apply Ideal.span_le.mpr
    rintro _ (⟨p,rfl⟩|⟨k,rfl⟩)
    · simp [segreMinor]
    · simp [segreLinear]

/-- The actual coordinate nilpotence certificate supplied by the
Nullstellensatz, for every genuinely product-free coefficient map. -/
theorem segre_coordinate_powers_in_output_and_minor_ideal
    {I J K : Type} [Fintype I] [Fintype J]
    (L : K → I×J → ℂ)
    (hfree : ∀ (x : I → ℂ) (y : J → ℂ), x ≠ 0 → y ≠ 0 →
      ∃ k, (∑ p, L k p*(x p.1*y p.2)) ≠ 0) :
    ∀ p : I×J, ∃ n : ℕ, (X p)^n ∈ segreZeroIdeal L := by
  intro p
  apply Ideal.mem_radical_iff.mp
  rw [←vanishingIdeal_zeroLocus_eq_radical,segre_zero_locus_only_origin_of_product_free L hfree]
  exact (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp)

#print axioms segre_minors_nonzero_solution_is_nonzero_simple_tensor
#print axioms segre_zero_locus_only_origin_of_product_free
#print axioms segre_coordinate_powers_in_output_and_minor_ideal

/-- Homogeneous multiplication shifts literal graded components;
this allows the Nullstellensatz power equations to be kept in the
actual total degree. -/
theorem segre_homogeneousComponent_mul_right
    {σ : Type} (p q : MvPolynomial σ ℂ) (d k : ℕ)
    (hq : q.IsHomogeneous k) (hkd : k ≤ d) :
    homogeneousComponent d (p*q) = homogeneousComponent (d-k) p*q := by
  classical
  conv_lhs => rw [←sum_homogeneousComponent p,Finset.sum_mul,map_sum]
  rw [Finset.sum_eq_single (d-k)]
  · rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous (d-k) p).mul hq),Nat.sub_add_cancel hkd,if_pos rfl]
  · intro j _ hj
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j p).mul hq)]
    exact if_neg (by omega)
  · intro h
    have hlt : p.totalDegree < d-k := by
      simp only [Finset.mem_range,not_lt] at h
      omega
    rw [homogeneousComponent_eq_zero _ _ hlt,zero_mul,map_zero]

#print axioms segre_homogeneousComponent_mul_right

/-- The actual Segre parametrization; the 2×2 generators vanish
identically under this map, not just on complex points. -/
noncomputable def segreParam {I J : Type} :
    MvPolynomial (I×J) ℂ →ₐ[ℂ] MvPolynomial (I ⊕ J) ℂ :=
  aeval fun p : I×J => X (Sum.inl p.1)*X (Sum.inr p.2)

theorem segre_param_minor_zero {I J : Type} (q : (I×I)×(J×J)) :
    segreParam (segreMinor q)=0 := by
  simp [segreParam,segreMinor]
  ring

/-- Lift the coordinate nilpotence into actual homogeneous recurrence
relations in the Segre parameter ring. Every coefficient on an output
linear form has degree one less in tensor coordinates. -/
theorem segre_coordinate_power_has_homogeneous_output_recurrence
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (L : K → I×J → ℂ)
    (hfree : ∀ (x : I → ℂ) (y : J → ℂ), x ≠ 0 → y ≠ 0 →
      ∃ k, (∑ p, L k p*(x p.1*y p.2)) ≠ 0)
    (p : I × J) :
    ∃ (n : ℕ) (c : K → MvPolynomial (I×J) ℂ),
      (∀ k, (c k).IsHomogeneous (n+1)) ∧
      (segreParam (X p))^(n+2) = ∑ k, segreParam (c k)*segreParam (segreLinear (L k)) := by
  classical
  obtain ⟨n,hn⟩ := segre_coordinate_powers_in_output_and_minor_ideal L hfree p
  have hp : X p^(n+2) ∈ segreZeroIdeal L := by
    simpa only [pow_add] using Ideal.mul_mem_right (X p^2) (segreZeroIdeal L) hn
  rw [segreZeroIdeal,Ideal.span_union,Submodule.mem_sup] at hp
  obtain ⟨a,ha,b,hb,hEq⟩ := hp
  obtain ⟨ca,hca⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  obtain ⟨cb,hcb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  have hf : ∀ k : K, (segreLinear (L k)).IsHomogeneous 1 := by
    intro k
    apply IsHomogeneous.sum
    intro q _
    exact isHomogeneous_C_mul_X _ _
  have hm : ∀ q : (I×I)×(J×J), (segreMinor q).IsHomogeneous 2 := by
    intro q
    exact ((isHomogeneous_X (R:=ℂ) (q.1.1,q.2.1)).mul
      (isHomogeneous_X (R:=ℂ) (q.1.2,q.2.2))).sub
      ((isHomogeneous_X (R:=ℂ) (q.1.1,q.2.2)).mul
      (isHomogeneous_X (R:=ℂ) (q.1.2,q.2.1)))
  have hg := congrArg (homogeneousComponent (n+2)) ((congrArg₂ (·+·) hca hcb).trans hEq)
  rw [map_add,map_sum,map_sum,homogeneousComponent_of_mem (by
    simpa using (isHomogeneous_X (R:=ℂ) p).pow (n+2)),if_pos rfl] at hg
  simp_rw [segre_homogeneousComponent_mul_right _ _ (n+2) 2 (hm _) (by omega),
    segre_homogeneousComponent_mul_right _ _ (n+2) 1 (hf _) (by omega)] at hg
  have H := congrArg (segreParam (I:=I) (J:=J)) hg
  simp only [map_add,map_sum,map_mul,segre_param_minor_zero,mul_zero,Finset.sum_const_zero,zero_add,map_pow] at H
  exact ⟨n, fun k => homogeneousComponent (n+1) (cb k),
    fun k => homogeneousComponent_isHomogeneous _ _,by simpa [show n+2-1=n+1 by omega] using H.symm⟩

#print axioms segre_param_minor_zero
#print axioms segre_coordinate_power_has_homogeneous_output_recurrence

/-- A graded recurrence reduces tensor-coordinate monomials in
strictly decreasing degree. Thus the actual image algebra is a
finite module over the algebra generated by the output forms. -/
theorem homogeneous_power_recurrence_gives_finite_output_module
    {σ K A : Type} [Finite σ] [Fintype K] [CommRing A] [Algebra ℂ A]
    (π : MvPolynomial σ ℂ →ₐ[ℂ] A) (hπ : Function.Surjective π)
    (L : K → A)
    (recurs : ∀ p : σ, ∃ (n : ℕ) (c : K → MvPolynomial σ ℂ),
      (∀ k, (c k).IsHomogeneous (n+1)) ∧
      (π (X p))^(n+2) = ∑ k, π (c k)*L k) :
    Module.Finite (Algebra.adjoin ℂ (Set.range L)) A := by
  classical
  choose n c hc hr using recurs
  let B := Algebra.adjoin ℂ (Set.range L)
  let D := {m : σ →₀ ℕ // ∀ i, m i < n i+2}
  let enc (m : D) (i : σ) : Fin (n i+2) := ⟨m.val i,m.2 i⟩
  have hen : Function.Injective enc := by
    intro m m' h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  letI : Finite D := Finite.of_injective enc hen
  let W : Submodule B A := Submodule.span B (Set.range (fun m : D => π (monomial m.val (1:ℂ))))
  have hB (k : K) : L k ∈ B := Algebra.subset_adjoin ⟨k,rfl⟩
  have hbounded (m : σ →₀ ℕ) (a : ℂ) (hm : ∀ i, m i < n i+2) :
      π (monomial m a) ∈ W := by
    have h : π (monomial m (1:ℂ)) ∈ W := Submodule.subset_span ⟨⟨m,hm⟩,rfl⟩
    have h' := W.smul_mem (algebraMap ℂ B a) h
    have hp : C a * monomial m 1 = monomial m a := by rw [C_mul_monomial,mul_one]
    rw [←hp,map_mul]
    change (algebraMap ℂ A a)*π (monomial m 1) ∈ W at h'
    simpa only [show π (C a)=algebraMap ℂ A a from π.commutes a] using h'
  have H (d : ℕ) : ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous d → π p ∈ W := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hp
      rw [p.as_sum,map_sum]
      apply W.sum_mem
      intro m hm
      have hmd : m.degree=d := by simpa only [Finsupp.degree_eq_weight_one] using hp (mem_support_iff.mp hm)
      by_cases hb : ∀ i, m i<n i+2
      · exact hbounded m _ hb
      · push_neg at hb
        obtain ⟨i,hi⟩ := hb
        let v := Finsupp.single i (n i+2)
        have hv : v ≤ m := by
          intro j
          by_cases hj : j=i
          · subst j
            simpa [v] using hi
          · simp [v,Finsupp.single_apply,Ne.symm hj]
        let m' := m-v
        have hmv : m'+v=m := tsub_add_cancel_of_le hv
        have hdv : v.degree=n i+2 := Finsupp.degree_single _ _
        have hd : m'.degree+(n i+2)=d := by
          rw [←hdv,←Finsupp.degree_add,hmv,hmd]
        have hf : m'.degree+(n i+1)<d := by omega
        rw [←hmv,monomial_add_single,map_mul,map_pow,hr i,Finset.mul_sum]
        apply W.sum_mem
        intro k _
        have hk : π (monomial m' (coeff m p)*c i k) ∈ W :=
          ih _ hf _ ((isHomogeneous_monomial _ rfl).mul (hc i k))
        have hs := W.smul_mem (⟨L k,hB k⟩ : B) hk
        change L k * π (monomial m' (coeff m p)*c i k) ∈ W at hs
        simpa only [map_mul,hmv,mul_assoc,mul_comm,mul_left_comm] using hs
  have all (a : A) : a ∈ W := by
    obtain ⟨p,rfl⟩ := hπ a
    rw [←sum_homogeneousComponent p,map_sum]
    exact W.sum_mem fun d _ => H d _ (homogeneousComponent_isHomogeneous d p)
  apply Module.finite_def.mpr
  have hW : W = ⊤ := top_unique fun a _ => all a
  rw [←hW]
  exact Submodule.fg_span (Set.finite_range _)

#print axioms homogeneous_power_recurrence_gives_finite_output_module

/-- The row/column star contains |I|+|J|−1 actual algebraically
independent Segre coordinates. The left inverse lives in a fraction
field and only divides by the central nonzero variable. -/
theorem segre_star_algebraically_independent
    {I J : Type} (i₀ : I) (j₀ : J) :
    AlgebraicIndependent ℂ (fun t : I ⊕ {j : J // j ≠ j₀} =>
      (Sum.elim (fun i => X (Sum.inl i)*X (Sum.inr j₀))
        (fun j : {j : J // j ≠ j₀} => X (Sum.inl i₀)*X (Sum.inr j.1)) t :
          MvPolynomial (I ⊕ J) ℂ)) := by
  classical
  let S := I ⊕ {j : J // j ≠ j₀}
  let P := MvPolynomial S ℂ
  let F := FractionRing P
  letI : Field F := inferInstance
  let ι : P →ₐ[ℂ] F := IsScalarTower.toAlgHom ℂ P F
  have hi : Function.Injective ι := IsFractionRing.injective P F
  let v (s : S) : F := ι (X s)
  have hv : v (Sum.inl i₀) ≠ 0 := fun h => X_ne_zero (Sum.inl i₀) (hi (by simpa [v] using h))
  let q (j : J) : F := if h : j = j₀ then 1 else v (Sum.inr ⟨j,h⟩)/v (Sum.inl i₀)
  let φ : MvPolynomial (I ⊕ J) ℂ →ₐ[ℂ] F := aeval (Sum.elim (fun i => v (Sum.inl i)) q)
  let g (t : S) : MvPolynomial (I ⊕ J) ℂ :=
    Sum.elim (fun i => X (Sum.inl i)*X (Sum.inr j₀))
      (fun j : {j : J // j ≠ j₀} => X (Sum.inl i₀)*X (Sum.inr j.1)) t
  have hφ : φ.comp (aeval g) = ι := by
    apply algHom_ext
    intro t
    rw [AlgHom.comp_apply,aeval_X]
    change φ (g t)=v t
    rcases t with i|j
    · change φ (X (Sum.inl i)*X (Sum.inr j₀)) = _
      simp [φ,q]
    · change φ (X (Sum.inl i₀)*X (Sum.inr j.1)) = _
      rw [map_mul]
      simp only [φ,aeval_X,Sum.elim_inl,Sum.elim_inr]
      rw [show q j.1 = v (Sum.inr j)/v (Sum.inl i₀) by simp [q,j.2]]
      rw [mul_comm,div_mul_cancel₀ _ hv]
  apply (algebraicIndependent_iff_injective_aeval).mpr
  intro f1 f2 hh
  apply hi
  exact (congrArg (fun G : P →ₐ[ℂ] F => G f1) hφ).symm.trans
    ((congrArg φ hh).trans (congrArg (fun G : P →ₐ[ℂ] F => G f2) hφ))

#print axioms segre_star_algebraically_independent

/-- The full algebraic Hopf dimension lemma for arbitrary finite
factors, in literal coefficient coordinates. -/
theorem segre_hopf_finite_output_bound
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J]
    (L : K → I×J → ℂ)
    (hfree : ∀ (x : I → ℂ) (y : J → ℂ), x ≠ 0 → y ≠ 0 →
      ∃ k, (∑ p, L k p*(x p.1*y p.2)) ≠ 0) :
    Fintype.card I+Fintype.card J-1 ≤ Fintype.card K := by
  classical
  let s := segreParam (I:=I) (J:=J)
  let A := s.range
  let π : MvPolynomial (I×J) ℂ →ₐ[ℂ] A := s.rangeRestrict
  let Q (k : K) : A := π (segreLinear (L k))
  have hrec (p : I×J) :
      ∃ (n : ℕ) (c : K → MvPolynomial (I×J) ℂ),
        (∀ k, (c k).IsHomogeneous (n+1)) ∧ (π (X p))^(n+2)=∑ k, π (c k)*Q k := by
    obtain ⟨n,c,hc,h⟩ := segre_coordinate_power_has_homogeneous_output_recurrence L hfree p
    refine ⟨n,c,hc,?_⟩
    apply (show Function.Injective s.range.val from Subtype.val_injective)
    have hπ (t : MvPolynomial (I×J) ℂ) : s.range.val (π t)=s t := rfl
    simpa only [map_sum,map_mul,map_pow,Q,hπ] using h
  letI : Module.Finite (Algebra.adjoin ℂ (Set.range Q)) A :=
    homogeneous_power_recurrence_gives_finite_output_module π s.rangeRestrict_surjective Q hrec
  have hUpper : Algebra.trdeg ℂ A ≤ Cardinal.mk K :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range Q)).trans Cardinal.mk_range_le
  let i₀ : I := Classical.choice inferInstance
  let j₀ : J := Classical.choice inferInstance
  let S := I ⊕ {j : J // j ≠ j₀}
  let x (t : S) : A := Sum.elim (fun i => π (X (i,j₀)))
      (fun j : {j : J // j ≠ j₀} => π (X (i₀,j.1))) t
  have hInd : AlgebraicIndependent ℂ x := by
    apply AlgebraicIndependent.of_comp s.range.val
    have hx : s.range.val ∘ x = (fun t : S =>
      (Sum.elim (fun i => X (Sum.inl i)*X (Sum.inr j₀))
        (fun j : {j : J // j ≠ j₀} => X (Sum.inl i₀)*X (Sum.inr j.1)) t :
          MvPolynomial (I ⊕ J) ℂ)) := by
      funext t
      rcases t with i|j
      · change segreParam (X (i,j₀)) = _
        simp [segreParam]
      · change segreParam (X (i₀,j.1)) = _
        simp [segreParam]
    rw [hx]
    exact segre_star_algebraically_independent i₀ j₀
  have hCard : Cardinal.mk S ≤ Cardinal.mk K := hInd.cardinalMk_le_trdeg.trans hUpper
  have hNat : Fintype.card S ≤ Fintype.card K := by
    rw [Cardinal.mk_fintype,Cardinal.mk_fintype] at hCard
    exact_mod_cast hCard
  have hS : Fintype.card S=Fintype.card I+(Fintype.card J-1) := by
    dsimp only [S]
    rw [Fintype.card_sum,Fintype.card_subtype_compl (fun j => j=j₀),Fintype.card_subtype_eq]
  have hJ : 0 < Fintype.card J := Fintype.card_pos
  omega

#print axioms segre_hopf_finite_output_bound

/-- General product-free kernel/Segre lower bound for a bilinear map
over the complex numbers. No imported projective-dimension statement
or finite-rectangle assumption is used. -/
theorem product_free_bilinear_target_dimension_hopf
    {A B E : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (hA : 0 < Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hfree : ∀ a : A, a ≠ 0 → ∀ b : B, b ≠ 0 → C₀ a b ≠ 0) :
    Module.finrank ℂ A+Module.finrank ℂ B-1 ≤ Module.finrank ℂ E := by
  classical
  let a := Module.finBasis ℂ A
  let b := Module.finBasis ℂ B
  let e := Module.finBasis ℂ E
  let I := Fin (Module.finrank ℂ A)
  let J := Fin (Module.finrank ℂ B)
  let K := Fin (Module.finrank ℂ E)
  letI : Nonempty I := ⟨⟨0,hA⟩⟩
  letI : Nonempty J := ⟨⟨0,hB⟩⟩
  let L (k : K) (p : I×J) : ℂ := e.equivFun (C₀ (a p.1) (b p.2)) k
  have hL (x : I → ℂ) (y : J → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃ k, (∑ p : I×J, L k p*(x p.1*y p.2)) ≠ 0 := by
    let u := a.equivFun.symm x
    let v := b.equivFun.symm y
    have hu : u ≠ 0 := fun H => hx (a.equivFun.symm.injective (by simpa only [map_zero] using H))
    have hv : v ≠ 0 := fun H => hy (b.equivFun.symm.injective (by simpa only [map_zero] using H))
    by_contra! hh
    apply hfree u hu v hv
    apply e.equivFun.injective
    ext k
    rw [map_zero,Pi.zero_apply]
    have hux : ∑ i : I, x i • a i = u := by
      have H := a.sum_equivFun u
      change (∑ i : I, a.equivFun (a.equivFun.symm x) i • a i)=u at H
      simpa only [LinearEquiv.apply_symm_apply] using H
    have hvy : ∑ j : J, y j • b j = v := by
      have H := b.sum_equivFun v
      change (∑ j : J, b.equivFun (b.equivFun.symm y) j • b j)=v at H
      simpa only [LinearEquiv.apply_symm_apply] using H
    rw [←hux,←hvy]
    have hh' := hh k
    rw [Fintype.sum_prod_type,Finset.sum_comm] at hh'
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,L,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using hh'
  simpa only [I,J,K,Fintype.card_fin] using segre_hopf_finite_output_bound L hL

#print axioms product_free_bilinear_target_dimension_hopf

/-- The manuscript's full Segre lower bound is a theorem for the
actual image of every no-product-zero rectangle. -/
theorem complex_gram_product_free_dimension_bound
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) : ProductFreeDimensionBound C₀ := by
  intro X Y hX hY hfree
  let S := gramSpan C₀ X Y
  let D : X →ₗ[ℂ] Y →ₗ[ℂ] S :=
    { toFun := fun x => ((C₀ x).domRestrict Y).codRestrict S fun y =>
        Submodule.subset_span ⟨x,x.2,y,y.2,rfl⟩
      map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (by simp)
      map_smul' := fun r x => LinearMap.ext fun z => Subtype.ext (by simp) }
  have hD (x : X) (hx : x ≠ 0) (y : Y) (hy : y ≠ 0) : D x y ≠ 0 := by
    intro h
    exact hfree x x.2 (fun hn => hx (Subtype.ext hn)) y y.2 (fun hn => hy (Subtype.ext hn))
      (congrArg Subtype.val h)
  exact product_free_bilinear_target_dimension_hopf D hX hY hD

/-- Actual nonzero product-zero existence in the strictly subcritical
regime, with no restriction on either local dimension. -/
theorem actual_product_zero_of_subcritical_gram_rank
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (hA : 0 < Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hSub : Module.finrank ℂ (gramSpan C₀ ⊤ ⊤) < Module.finrank ℂ A+Module.finrank ℂ B-1) :
    ∃ a : A, ∃ b : B, a ≠ 0 ∧ b ≠ 0 ∧ C₀ a b=0 := by
  classical
  by_contra h
  have hR := complex_gram_product_free_dimension_bound C₀ ⊤ ⊤
    (by simpa only [finrank_top] using hA) (by simpa only [finrank_top] using hB)
    (fun a _ ha b _ hb h0 => h ⟨a,b,ha,hb,h0⟩)
  rw [finrank_top,finrank_top] at hR
  omega

/-- Complete literal large-core maximal zero-fiber descent, with
no artificial ambient determinant or small-factor restriction. -/
theorem large_crossed_gram_core_actual_maximal_zero_fiber_step
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp) (d : ℕ)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hA : d+3 ≤ Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C₀.flip b))) :
    ∃ (b₀ : B) (U H : Submodule ℂ A),
      b₀ ≠ 0 ∧ U=LinearMap.ker (C₀.flip b₀) ∧ IsCompl U H ∧
      0 < Module.finrank ℂ (zeroFiber C₀ U) ∧
      surplus C₀ U+Module.finrank ℂ H ≤ d+1 ∧
      CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C₀ U) := by
  have hsub : Module.finrank ℂ (gramSpan C₀ ⊤ ⊤) < Module.finrank ℂ A+Module.finrank ℂ B-1 := by
    have he := Submodule.finrank_le (gramSpan C₀ ⊤ ⊤)
    omega
  have hz := actual_product_zero_of_subcritical_gram_rank C₀ (by omega) hB hsub
  obtain ⟨b₀,U,H,hb,hU,hUH,_,hp,hV,hmax⟩ := choose_maximal_actual_first_zero_fiber C₀ hz htwo
  let hS := complex_gram_product_free_dimension_bound C₀
  let hR := compressed_local_rank_bound_from_crossgram C₀ Cp g
  have hr := hS H (zeroFiber C₀ U) (by omega) hV (fun a ha ha0 b hB' hb0 =>
    maximal_fiber_no_product_zero C₀ U H hUH.disjoint hmax ha ha0 hB' hb0)
  have hbudget := rectangle_rank_budget g hR U H d hE hr
  exact ⟨b₀,U,H,hb,hU,hUH,hV,hbudget,maximal_rectangle_compressionStep
     g hR hS d hE U H hUH hp hV hmax⟩

#print axioms complex_gram_product_free_dimension_bound
#print axioms actual_product_zero_of_subcritical_gram_rank
#print axioms large_crossed_gram_core_actual_maximal_zero_fiber_step
end PPTRank
