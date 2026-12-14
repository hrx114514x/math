import Suite.RankV10FixedInnerShift
import Suite.RankV10OriginalThreeD
import Suite.RankV10ResidualRankDrop
import Suite.RankV10PointwiseSharedShift
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- A complex polynomial vanishing on a real line outside the roots of
a nonzero real polynomial vanishes identically. This is the
dense-to-everywhere step for the augmented maximal minors. -/
theorem complex_poly_eq_zero_of_real_cofinite_roots
    (P : Polynomial ℂ) (Q : Polynomial ℝ) (hQ : Q≠0)
    (h : ∀ t : ℝ, Q.eval t≠0 → P.eval (t:ℂ)=0) : P=0 := by
  classical
  by_contra hP
  have badQ := Polynomial.finite_setOf_isRoot hQ
  have badP := (Polynomial.finite_setOf_isRoot hP).preimage
    (Complex.ofReal_injective.injOn : Set.InjOn (fun t : ℝ => (t:ℂ)) _)
  have hf : (Set.univ : Set ℝ) ⊆ {t | Q.IsRoot t} ∪
      ((fun t : ℝ => (t:ℂ)) ⁻¹' {z | P.IsRoot z}) := by
    intro t _
    by_cases ht : Q.eval t=0
    · exact Or.inl ht
    · exact Or.inr (h t ht)
  have HH := (badQ.union badP).subset hf
  exact Set.infinite_univ HH

/-- Generic line-polynomial nonvanishing plus one common witness
suffices to spread the zero of one polynomially varying complex
constraint to all parameters, including the exceptional slices. -/
theorem complex_constraint_zero_from_common_real_line_polynomial_witness
    {A ι : Type*} [AddCommGroup A] [Module ℝ A]
    (f : ι → A → ℝ) (G : A → ℂ) (good : Finset ι)
    (y : A) (hy : ∀ i ∈ good, f i y≠0)
    (lineF : ∀ i x, ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t=f i (x+t • (y-x)))
    (lineG : ∀ x, ∃ P : Polynomial ℂ, ∀ t : ℝ, P.eval (t:ℂ)=G (x+t • (y-x)))
    (h : ∀ a, (∀ i ∈ good, f i a≠0) → G a=0) :
    ∀ a, G a=0 := by
  classical
  intro a
  choose Q hQ using fun i => lineF i a
  obtain ⟨P,hP⟩ := lineG a
  let T : Polynomial ℝ := ∏ i ∈ good, Q i
  have hT : T≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hz
    have H := hQ i 1
    exact hy i hi (by simpa [hz] using H.symm)
  have hP0 : P=0 := by
    apply complex_poly_eq_zero_of_real_cofinite_roots P T hT
    intro t ht
    rw [hP]
    apply h
    intro i hi hf
    have hzero : (Q i).eval t=0 := (hQ i t).trans hf
    apply ht
    change (Polynomial.evalRingHom t) T=0
    rw [show T = ∏ i ∈ good, Q i by rfl,map_prod]
    exact Finset.prod_eq_zero hi hzero
  have H := hP 0
  simpa [hP0] using H.symm

#print axioms complex_poly_eq_zero_of_real_cofinite_roots
#print axioms complex_constraint_zero_from_common_real_line_polynomial_witness

/-- Every multivariate complex polynomial evaluates to a univariate
complex polynomial on each real-parameter affine complex line. -/
theorem mvPolynomial_has_real_affine_line_polynomial
    {σ : Type*} (F : MvPolynomial σ ℂ) (x y : σ → ℂ) :
    ∃ P : Polynomial ℂ, ∀ t : ℝ, P.eval (t:ℂ)=MvPolynomial.eval
      (fun i => x i+(t:ℂ)*(y i-x i)) F := by
  let line : σ → Polynomial ℂ := fun i => Polynomial.C (x i)+Polynomial.X*Polynomial.C (y i-x i)
  let φ := MvPolynomial.eval₂Hom Polynomial.C line
  refine ⟨φ F,?_⟩
  intro t
  let ev := Polynomial.evalRingHom (t:ℂ)
  have hComp : ev.comp φ = MvPolynomial.eval (fun i => x i+(t:ℂ)*(y i-x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.eval (t:ℂ) ((MvPolynomial.eval₂Hom Polynomial.C line) (MvPolynomial.C r)) = _
      rw [MvPolynomial.eval₂Hom_C,Polynomial.eval_C,MvPolynomial.eval_C]
    · intro i
      change Polynomial.eval (t:ℂ) ((MvPolynomial.eval₂Hom Polynomial.C line) (MvPolynomial.X i)) = _
      simp [line]
  exact DFunLike.congr_fun hComp F

#print axioms mvPolynomial_has_real_affine_line_polynomial

/-- An injective finite rectangular complex matrix has a nonzero
square maximal minor, with no restriction on the number of extra
rows. The selected rows are an actual basis subset of the row range. -/
theorem injective_rectangular_matrix_has_nonzero_maximal_minor
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix m n ℂ)
    (hA : Function.Injective A.mulVec) :
    ∃ j : n ↪ m, (A.submatrix j id).det≠0 := by
  classical
  let W := Set.range (fun i : m => A i)
  have hAtr : Module.finrank ℂ (LinearMap.range Aᵀ.mulVecLin)=Fintype.card n := by
    have hh := (LinearEquiv.ofInjective A.mulVecLin hA).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at hh
    change Aᵀ.rank=Fintype.card n
    rw [Matrix.rank_transpose]
    exact hh.symm
  have hTR : LinearMap.range Aᵀ.mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hAtr,Module.finrank_fintype_fun_eq_card]
  have hLin : Aᵀ.mulVecLin=Fintype.linearCombination ℂ (fun i : m => A i) := by
    apply LinearMap.ext
    intro x
    funext k
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hW : Submodule.span ℂ W=⊤ := by
    rw [hLin,Fintype.range_linearCombination] at hTR
    exact hTR
  have empty : LinearIndepOn ℂ id (∅ : Set (n→ℂ)) := linearIndepOn_empty ℂ id
  have sub : (∅ : Set (n→ℂ))⊆W := Set.empty_subset _
  let R := empty.extend sub
  have hRW : R ⊆ W := empty.extend_subset sub
  have hSpan : Submodule.span ℂ R=⊤ := by rw [empty.span_extend_eq_span sub,hW]
  have hRfin : R.Finite := (Set.finite_range _).subset hRW
  letI : Fintype R := hRfin.fintype
  let br : Basis R ℂ (n→ℂ) := Basis.mk (empty.linearIndepOn_extend sub)
    (by change ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : R → (n→ℂ))); rw [Subtype.range_coe,hSpan])
  have card : Fintype.card n=Fintype.card R := by
    rw [←Module.finrank_eq_card_basis br,Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq card
  have pick (r : R) : ∃ i : m, A i=(r:n→ℂ) := hRW r.2
  choose j hj using pick
  have hinj : Function.Injective j := by
    intro u v h
    apply Subtype.ext
    rw [←hj u,←hj v,h]
  let jE : n ↪ m := ⟨fun i => j (e i),hinj.comp e.injective⟩
  let S := A.submatrix jE id
  have hSi : Function.Injective S.mulVec := by
    intro u v he
    apply hA
    funext i
    let f : (n→ℂ) →ₗ[ℂ] ℂ := {
      toFun := fun row => row ⬝ᵥ (u-v)
      map_add' := by intro x y; exact add_dotProduct x y (u-v)
      map_smul' := by intro c x; exact smul_dotProduct c x (u-v) }
    have hb (r : R) : f (br r)=0 := by
      have H := congrFun he (e.symm r)
      let i := e.symm r
      change ((∑ k, A (j (e i)) k*u k))=(∑ k, A (j (e i)) k*v k) at H
      have hbr : br r=(r:n→ℂ) := Basis.mk_apply _ _ _
      rw [hbr]
      change ((r:n→ℂ) ⬝ᵥ (u-v))=0
      rw [←hj r,dotProduct_sub,sub_eq_zero]
      have hi : e i=r := e.apply_symm_apply r
      simpa only [hi,dotProduct] using H
    have hz : f=0 := br.ext (fun r => hb r)
    have hi : f (A i)=0 := DFunLike.congr_fun hz (A i)
    change (A i ⬝ᵥ (u-v))=0 at hi
    rw [dotProduct_sub,sub_eq_zero] at hi
    exact hi
  exact ⟨jE,((Matrix.isUnit_iff_isUnit_det S).mp (Matrix.mulVec_injective_iff_isUnit.mp hSi)).ne_zero⟩

#print axioms injective_rectangular_matrix_has_nonzero_maximal_minor

/-- A common real-algebraically generic family of solvable rectangular
systems has solutions on the entire nonvanishing locus of any
prescribed square maximal minor. This is the exact dense-to-basic-open
step required by the common-shift Cramer theorem. -/
theorem rectangular_polynomial_solution_extends_to_maximal_minor_basic_open
    {σ n m ι : Type} [Fintype n] [DecidableEq n]
    (A : Matrix m n (MvPolynomial σ ℂ)) (b : m → MvPolynomial σ ℂ) (j : n → m)
    (f : ι → (σ→ℂ) → ℝ) (G : Finset ι)
    (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s + (t:ℂ)*(y s-x s)))
    (sol : ∀ z, (∀ i ∈ G, f i z≠0) →
      ∃ x : n→ℂ, A.map (MvPolynomial.eval z) *ᵥ x = MvPolynomial.eval z ∘ b) :
    ∀ z, MvPolynomial.eval z (A.submatrix j id).det≠0 →
      ∃ x : n→ℂ, A.map (MvPolynomial.eval z) *ᵥ x = MvPolynomial.eval z ∘ b := by
  classical
  let P := A.submatrix j id
  let b₀ := b ∘ j
  let d := P.det
  let num := P.cramer b₀
  let W (r : m) := (A *ᵥ num) r - d*b r
  letI : Module ℝ (σ→ℂ) := Module.compHom (σ→ℂ) (algebraMap ℝ ℂ)
  have hW (r : m) (z : σ→ℂ) : MvPolynomial.eval z (W r)=0 := by
    refine complex_constraint_zero_from_common_real_line_polynomial_witness f
      (fun z => MvPolynomial.eval z (W r)) G y hy ?_ ?_ ?_ z
    · intro i x
      obtain ⟨Q,hQ⟩ := line i x
      refine ⟨Q,?_⟩
      intro t
      exact hQ t
    · intro x
      obtain ⟨Q,hQ⟩ := mvPolynomial_has_real_affine_line_polynomial (W r) x y
      refine ⟨Q,?_⟩
      intro t
      exact hQ t
    · intro x hx
      obtain ⟨u,hu⟩ := sol x hx
      let ev := MvPolynomial.eval x
      have hs : (ev.mapMatrix P) *ᵥ u=ev ∘ b₀ := by
        funext i
        have H := congrFun hu (j i)
        exact H
      have hN (i : n) : ev (num i)=ev d*u i := by
        change ev (P.cramer b₀ i)=ev P.det*u i
        rw [map_cramer_numerator,Matrix.cramer_eq_adjugate_mulVec,
          cramer_num_eq_minor_times_coordinate _ u _ hs,RingHom.map_det]
      have hNv : ev ∘ num=(ev d) • u := by
        funext i
        exact hN i
      dsimp only [W]
      change ev ((A *ᵥ num) r-d*b r)=0
      rw [map_sub,map_mul,show ev ((A *ᵥ num) r)=((A.map ev) *ᵥ (ev∘num)) r from
        RingHom.map_mulVec ev A num r,hNv]
      change ((A.map ev).mulVecLin ((ev d) • u)) r-ev d*ev (b r)=0
      rw [map_smul]
      change ev d*((A.map ev) *ᵥ u) r-ev d*ev (b r)=0
      rw [hu,Function.comp_apply,sub_self]
  intro z hz
  let ev := MvPolynomial.eval z
  let u : n→ℂ := (ev d)⁻¹ • (ev ∘ num)
  refine ⟨u,?_⟩
  funext r
  have H := hW r z
  change ev ((A *ᵥ num) r-d*b r)=0 at H
  rw [map_sub,map_mul,show ev ((A *ᵥ num) r)=((A.map ev) *ᵥ (ev∘num)) r from
    RingHom.map_mulVec ev A num r,sub_eq_zero] at H
  change ((A.map ev).mulVecLin ((ev d)⁻¹ • (ev∘num))) r=_
  rw [map_smul]
  change (ev d)⁻¹*((A.map ev) *ᵥ (ev∘num)) r=ev (b r)
  rw [H,←mul_assoc,inv_mul_cancel₀ hz,one_mul]

#print axioms rectangular_polynomial_solution_extends_to_maximal_minor_basic_open

/-- Generic pointwise solvability of an actual rectangular homogeneous
polynomial pencil, together with codimension-two injectivity failure,
gives one constant solution for every whole row. Maximal minors,
compatibility and extension from the real generic set are derived. -/
theorem constant_rectangular_polynomial_solution_of_real_generic_and_codim_two
    {σ n m ι κ : Type} [Fintype σ] [Fintype n] [Fintype m] [DecidableEq n] [Fintype κ]
    (A : Matrix m n (MvPolynomial σ ℂ)) (b : m → MvPolynomial σ ℂ)
    (W : κ → Submodule ℂ (σ→ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i)+2≤Module.finrank ℂ (σ→ℂ))
    (rankDrop : ∀ z, ¬Function.Injective (A.map (MvPolynomial.eval z)).mulVec →
      ∃ i, z ∈ W i)
    (entry : ∀ i j, scaleAllPolyVars σ ℂ (A i j)=Polynomial.X*Polynomial.C (A i j))
    (column : ∀ i, scaleAllPolyVars σ ℂ (b i)=Polynomial.X*Polynomial.C (b i))
    (f : ι → (σ→ℂ) → ℝ) (G : Finset ι)
    (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (injY : Function.Injective (A.map (MvPolynomial.eval y)).mulVec)
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s + (t:ℂ)*(y s-x s)))
    (sol : ∀ z, (∀ i ∈ G, f i z≠0) →
      ∃ x : n→ℂ, A.map (MvPolynomial.eval z) *ᵥ x = MvPolynomial.eval z ∘ b) :
    ∃ c : n→ℂ, A *ᵥ (fun i => MvPolynomial.C (c i))=b := by
  classical
  let AJ (j : n ↪ m) := A.submatrix j id
  let bJ (j : n ↪ m) := b ∘ j
  obtain ⟨j₀,hj₀⟩ := injective_rectangular_matrix_has_nonzero_maximal_minor _ injY
  have detEval (z : σ→ℂ) (j : n ↪ m) :
      MvPolynomial.eval z (AJ j).det = ((A.map (MvPolynomial.eval z)).submatrix j id).det := by
    rw [RingHom.map_det]
    rfl
  have hne : (AJ j₀).det≠0 := by
    intro H
    exact hj₀ (by simpa only [H,map_zero] using (detEval y j₀).symm)
  have drop (z : σ→ℂ) (hz : ∀ j : n ↪ m, MvPolynomial.eval z (AJ j).det=0) :
      ∃ i, z ∈ W i := by
    apply rankDrop
    intro h
    obtain ⟨j,hj⟩ := injective_rectangular_matrix_has_nonzero_maximal_minor _ h
    exact hj ((detEval z j).symm.trans (hz j))
  have openSol (z : σ→ℂ) (hz : MvPolynomial.eval z (AJ j₀).det≠0) :
      ∃ x : n→ℂ, A.map (MvPolynomial.eval z) *ᵥ x = MvPolynomial.eval z ∘ b :=
    rectangular_polynomial_solution_extends_to_maximal_minor_basic_open A b j₀ f G y hy line sol z hz
  have hsol (z : σ→ℂ) (hz : MvPolynomial.eval z (AJ j₀).det≠0) :
      ∃ x : n→ℂ, ∀ j : n ↪ m,
        (MvPolynomial.eval z).mapMatrix (AJ j) *ᵥ x = MvPolynomial.eval z ∘ bJ j := by
    obtain ⟨x,hx⟩ := openSol z hz
    exact ⟨x,fun j => funext fun k => congrFun hx (j k)⟩
  obtain ⟨c,hc⟩ := constant_shared_solution_of_pointwise_solvability_and_codim_two W codim AJ bJ
    j₀ hne drop (fun s i j => entry (s i) j) (fun s i => column (s i)) hsol
  refine ⟨c,?_⟩
  funext r
  apply polynomial_eq_of_agree_on_basic_open _ _ (AJ j₀).det hne
  intro z hz
  obtain ⟨x,hx⟩ := openSol z hz
  let ev := MvPolynomial.eval z
  have hs : (ev.mapMatrix (AJ j₀)) *ᵥ x = ev ∘ bJ j₀ :=
    funext fun k => congrFun hx (j₀ k)
  have hcr : (ev.mapMatrix (AJ j₀)) *ᵥ c = ev ∘ bJ j₀ := by
    funext k
    have H := congrArg (fun v : n→MvPolynomial σ ℂ => ev (v k)) (hc j₀)
    change ev ((AJ j₀ *ᵥ (fun i => MvPolynomial.C (c i))) k)=ev (bJ j₀ k) at H
    rw [RingHom.map_mulVec] at H
    have hey : ev ∘ (fun i => MvPolynomial.C (c i))=c := by
      funext i
      exact MvPolynomial.eval_C _
    rw [hey] at H
    exact H
  have hi : Function.Injective (ev.mapMatrix (AJ j₀)).mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [←RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hz
  have he : c=x := hi (hcr.trans hs.symm)
  rw [show ev ((A *ᵥ (fun i => MvPolynomial.C (c i))) r)=
      ((A.map ev) *ᵥ (ev∘(fun i => MvPolynomial.C (c i)))) r from
    RingHom.map_mulVec ev A _ r]
  have hp : (ev ∘ (fun i => MvPolynomial.C (c i)))=x := by
    funext i
    rw [Function.comp_apply,MvPolynomial.eval_C,he]
  rw [hp,hx,Function.comp_apply]

#print axioms constant_rectangular_polynomial_solution_of_real_generic_and_codim_two

/-- Polynomial realization of an actual complex-linear scalar entry. -/
noncomputable def affineLinearEntryPolynomial {σ : Type} [Fintype σ]
    (l : (σ→ℂ) →ₗ[ℂ] ℂ) : MvPolynomial σ ℂ := by
  classical
  exact ∑ i, MvPolynomial.C (l (Pi.single i 1))*MvPolynomial.X i

theorem evaluate_affineLinearEntryPolynomial
    {σ : Type} [Fintype σ] (l : (σ→ℂ) →ₗ[ℂ] ℂ) (x : σ→ℂ) :
    MvPolynomial.eval x (affineLinearEntryPolynomial l)=l x := by
  classical
  unfold affineLinearEntryPolynomial
  rw [map_sum]
  simp_rw [map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,mul_comm (l _)]
  have H : x=∑ i, x i • (Pi.single i 1 : σ→ℂ) := by
    funext i
    simp [Pi.single_apply]
  exact (by
    conv_rhs => rw [H]
    simp only [map_sum,map_smul,smul_eq_mul])

theorem affineLinearEntryPolynomial_degree_one_scale
    {σ : Type} [Fintype σ] (l : (σ→ℂ) →ₗ[ℂ] ℂ) :
    scaleAllPolyVars σ ℂ (affineLinearEntryPolynomial l) =
      Polynomial.X*Polynomial.C (affineLinearEntryPolynomial l) := by
  classical
  let c (i : σ) : MvPolynomial σ ℂ := MvPolynomial.C (l (Pi.single i 1))
  have hC (i : σ) : scaleAllPolyVars σ ℂ (c i)=Polynomial.C (c i) := by
    unfold scaleAllPolyVars
    rw [show c i = MvPolynomial.C (l (Pi.single i 1)) by rfl,MvPolynomial.eval₂Hom_C]
    rfl
  have hX (i : σ) : scaleAllPolyVars σ ℂ (MvPolynomial.X i) =
      Polynomial.X*Polynomial.C (MvPolynomial.X i) := by
    unfold scaleAllPolyVars
    simp
  change scaleAllPolyVars σ ℂ (∑ i, c i * MvPolynomial.X i)=_
  rw [map_sum,show affineLinearEntryPolynomial l=∑ i,c i*MvPolynomial.X i from rfl,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,hC,hX,map_mul]
  ring

#print axioms evaluate_affineLinearEntryPolynomial
#print axioms affineLinearEntryPolynomial_degree_one_scale

/-- Actual complex-linear rectangular families, not supplied
polynomial coordinates, have a constant shared correction under
the exact real-generic and codimension-two conditions. -/
theorem constant_rectangular_linear_solution_of_real_generic_and_codim_two
    {σ n m ι κ : Type} [Fintype σ] [Fintype n] [Fintype m] [DecidableEq n] [Fintype κ]
    (A : (σ→ℂ) →ₗ[ℂ] Matrix m n ℂ) (b : (σ→ℂ) →ₗ[ℂ] (m→ℂ))
    (W : κ → Submodule ℂ (σ→ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i)+2≤Module.finrank ℂ (σ→ℂ))
    (rankDrop : ∀ z, ¬Function.Injective (A z).mulVec → ∃ i, z ∈ W i)
    (f : ι → (σ→ℂ) → ℝ) (G : Finset ι)
    (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (injY : Function.Injective (A y).mulVec)
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s+(t:ℂ)*(y s-x s)))
    (sol : ∀ z, (∀ i ∈ G, f i z≠0) → ∃ x : n→ℂ, A z *ᵥ x = b z) :
    ∃ c : n→ℂ, ∀ z, A z *ᵥ c=b z := by
  classical
  let a₀ (i : m) (j : n) : (σ→ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj j).comp ((LinearMap.proj i).comp A)
  let b₀ (i : m) : (σ→ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp b
  let AP : Matrix m n (MvPolynomial σ ℂ) := Matrix.of (fun i j => affineLinearEntryPolynomial (a₀ i j))
  let BP (i : m) := affineLinearEntryPolynomial (b₀ i)
  have evA (z : σ→ℂ) : AP.map (MvPolynomial.eval z)=A z := by
    ext i j
    exact evaluate_affineLinearEntryPolynomial (a₀ i j) z
  have evB (z : σ→ℂ) : MvPolynomial.eval z ∘ BP=b z := by
    funext i
    exact evaluate_affineLinearEntryPolynomial (b₀ i) z
  obtain ⟨c,hc⟩ := constant_rectangular_polynomial_solution_of_real_generic_and_codim_two
    AP BP W codim (fun z h => rankDrop z (by simpa only [evA] using h))
    (fun i j => affineLinearEntryPolynomial_degree_one_scale (a₀ i j))
    (fun i => affineLinearEntryPolynomial_degree_one_scale (b₀ i))
    f G y hy (by simpa only [evA] using injY) line (fun z hz => by simpa only [evA,evB] using sol z hz)
  refine ⟨c,?_⟩
  intro z
  funext i
  have H := congrArg (fun v : m→MvPolynomial σ ℂ => MvPolynomial.eval z (v i)) hc
  change MvPolynomial.eval z ((AP *ᵥ (fun k => MvPolynomial.C (c k))) i)=MvPolynomial.eval z (BP i) at H
  rw [RingHom.map_mulVec,evA] at H
  have he : MvPolynomial.eval z ∘ (fun k => MvPolynomial.C (c k))=c := by
    funext k
    exact MvPolynomial.eval_C _
  have hf : MvPolynomial.eval z (BP i)=b z i := congrFun (evB z) i
  rw [he,hf] at H
  exact H

#print axioms constant_rectangular_linear_solution_of_real_generic_and_codim_two

/-- Basis transport of the true rectangular common-shift theorem to
arbitrary finite-dimensional linear spaces and actual pencil maps.
The codimension-two data are transported through the chosen basis,
rather than postulated for fabricated polynomial coefficients. -/
theorem constant_bilinear_pencil_solution_of_real_generic_and_codim_two
    {H V E σ n m ι κ : Type} [Fintype σ] [Fintype n] [Fintype m] [Fintype κ]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (e : Basis σ ℂ H) (v : Basis n ℂ V) (w : Basis m ℂ E)
    (A : H →ₗ[ℂ] V →ₗ[ℂ] E) (b : H →ₗ[ℂ] E)
    (W : κ → Submodule ℂ H)
    (codim : ∀ i, Module.finrank ℂ (W i)+2≤Module.finrank ℂ H)
    (rankDrop : ∀ h, ¬Function.Injective (A h) → ∃ i, h ∈ W i)
    (f : ι → (σ→ℂ) → ℝ) (G : Finset ι)
    (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (injY : Function.Injective (A (e.equivFun.symm y)))
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s+(t:ℂ)*(y s-x s)))
    (sol : ∀ z, (∀ i ∈ G, f i z≠0) →
      ∃ x : V, A (e.equivFun.symm z) x=b (e.equivFun.symm z)) :
    ∃ c : V, ∀ h : H, A h c=b h := by
  classical
  let M : (σ→ℂ) →ₗ[ℂ] Matrix m n ℂ :=
    { toFun := fun z => Matrix.of fun i j => w.equivFun (A (e.equivFun.symm z) (v j)) i
      map_add' := by
        intro z z'
        ext i j
        simp only [Matrix.of_apply,Matrix.add_apply,map_add,LinearMap.add_apply,Pi.add_apply]
      map_smul' := by
        intro c z
        ext i j
        simp only [Matrix.of_apply,Matrix.smul_apply,map_smul,LinearMap.smul_apply,Pi.smul_apply,
          RingHom.id_apply] }
  let rhs : (σ→ℂ) →ₗ[ℂ] (m→ℂ) :=
    w.equivFun.toLinearMap.comp (b.comp e.equivFun.symm.toLinearMap)
  have coord (z : σ→ℂ) (x : V) :
      M z *ᵥ v.equivFun x=w.equivFun (A (e.equivFun.symm z) x) := by
    funext i
    have H : w.equivFun (A (e.equivFun.symm z) x) i =
          w.equivFun (A (e.equivFun.symm z) (∑ j, v.equivFun x j • v j)) i := by rw [v.sum_equivFun]
    rw [H]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ j, w.equivFun (A (e.equivFun.symm z) (v j)) i * v.equivFun x j) = _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  let Wc (i : κ) := (W i).comap e.equivFun.symm.toLinearMap
  have hc (i : κ) : Module.finrank ℂ (Wc i)+2≤Module.finrank ℂ (σ→ℂ) := by
    let u : Wc i ≃ₗ[ℂ] W i :=
      { toFun := fun x => ⟨e.equivFun.symm x,x.2⟩
        invFun := fun x => ⟨e.equivFun x,by
          change e.equivFun.symm (e.equivFun (x:H)) ∈ W i
          simpa only [LinearEquiv.symm_apply_apply] using x.2⟩
        left_inv := fun x => Subtype.ext (e.equivFun.apply_symm_apply x)
        right_inv := fun x => Subtype.ext (e.equivFun.symm_apply_apply x)
        map_add' := fun x y => Subtype.ext (map_add _ _ _)
        map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
    rw [u.finrank_eq,←e.equivFun.finrank_eq]
    exact codim i
  have coordInj (z : σ→ℂ) (hinj : Function.Injective (A (e.equivFun.symm z))) :
      Function.Injective (M z).mulVec := by
    intro x y h
    have H := congrArg w.equivFun.symm h
    have hx := coord z (v.equivFun.symm x)
    have hy := coord z (v.equivFun.symm y)
    rw [LinearEquiv.apply_symm_apply] at hx hy
    rw [hx,hy,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at H
    exact v.equivFun.symm.injective (hinj H)
  have hd (z : σ→ℂ) (h : ¬Function.Injective (M z).mulVec) : ∃ i, z ∈ Wc i :=
    rankDrop _ (fun hi => h (coordInj z hi))
  have hsol (z : σ→ℂ) (hz : ∀ i ∈ G, f i z≠0) :
      ∃ c : n→ℂ, M z *ᵥ c=rhs z := by
    obtain ⟨c,hc⟩ := sol z hz
    exact ⟨v.equivFun c,(coord z c).trans (congrArg w.equivFun hc)⟩
  obtain ⟨c,hc⟩ :=
    constant_rectangular_linear_solution_of_real_generic_and_codim_two M rhs Wc hc hd f G
      y hy (coordInj y injY) line hsol
  refine ⟨v.equivFun.symm c,?_⟩
  intro h
  apply w.equivFun.injective
  have H := coord (e.equivFun h) (v.equivFun.symm c)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply,hc] at H
  exact H.symm.trans (by
    change w.equivFun (b (e.equivFun.symm (e.equivFun h)))=w.equivFun (b h)
    rw [LinearEquiv.symm_apply_apply])

#print axioms constant_bilinear_pencil_solution_of_real_generic_and_codim_two

/-- The manuscript's actual old-zero-fiber residual operator admits one
fixed correction for a given inner second direction whenever actual
pointwise corrections are available on the genuine generic set.
The finite codimension-two rank-drop cover is derived from crossed
Gram and the no-rank-one second-slice premise. -/
theorem actual_residual_generic_pointwise_correction_is_fixed
    {A B E E' σ n m ι : Type}
    [Fintype σ] [Fintype n] [Fintype m]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (U H : Submodule ℂ A) (comp : IsCompl U H)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis σ ℂ H) (v : Basis n ℂ (zeroFiber C U)) (w : Basis m ℂ E)
    (b : B) (f : ι → (σ→ℂ) → ℝ) (G : Finset ι)
    (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (injY : Function.Injective (fun s : zeroFiber C U => C (e.equivFun.symm y) s))
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s+(t:ℂ)*(y s-x s)))
    (sol : ∀ z, (∀ i ∈ G, f i z≠0) →
      ∃ s : zeroFiber C U, C (e.equivFun.symm z) s =
        C (e.equivFun.symm z) b-
          ((gramSpan C U ⊤).orthogonalProjection (C (e.equivFun.symm z) b):E)) :
    ∃ s : zeroFiber C U, ∀ h : H, C h s =
      C h b-((gramSpan C U ⊤).orthogonalProjection (C h b):E) := by
  classical
  let S := gramSpan C U ⊤
  let P : E →ₗ[ℂ] E := S.subtype.comp S.orthogonalProjection.toLinearMap
  let R : H →ₗ[ℂ] B →ₗ[ℂ] E := (LinearMap.id-P).compRight.comp (C.comp H.subtype)
  let F := residualOnComplement C U H
  let rhs : H →ₗ[ℂ] E := R.flip b
  obtain ⟨hEq,t,hCodim,hCover⟩ := residual_first_rank_drop_finite_codim_two C Cp g U H comp htwo
  have hrhs (h : H) : rhs h=C h b-(S.orthogonalProjection (C h b):E) := rfl
  have hInj : Function.Injective (F (e.equivFun.symm y)) := by
    intro x z he
    apply injY
    simpa only [F,hEq] using he
  let W (i : {i // i∈t}) := i.1
  have hc (i : {i // i∈t}) : Module.finrank ℂ (W i)+2≤Module.finrank ℂ H := hCodim i.1 i.2
  have hd (h : H) (hn : ¬Function.Injective (F h)) : ∃ i, h ∈ W i := by
    obtain ⟨K,hK,hh⟩ := hCover h hn
    exact ⟨⟨K,hK⟩,hh⟩
  have hs (z : σ→ℂ) (hz : ∀ i ∈ G, f i z≠0) : ∃ s, F (e.equivFun.symm z) s=rhs (e.equivFun.symm z) := by
    obtain ⟨s,hs⟩ := sol z hz
    exact ⟨s,by simpa only [F,hEq,hrhs] using hs⟩
  obtain ⟨s,hs⟩ := constant_bilinear_pencil_solution_of_real_generic_and_codim_two
    e v w F rhs W hc hd f G y hy hInj line hs
  exact ⟨s,fun h => by simpa only [F,hEq,hrhs] using hs h⟩

#print axioms actual_residual_generic_pointwise_correction_is_fixed

/-- A genuinely affine vector-valued map along real parameter lines
vanishes globally if it vanishes on a common polynomially generic
set. This permits globalization in the conjugate-linear primed side. -/
theorem affine_vector_zero_from_real_generic_lines
    {σ ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : (σ→ℂ) → E) (f : ι → (σ→ℂ) → ℝ) (G : Finset ι)
    (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s+(t:ℂ)*(y s-x s)))
    (affine : ∀ (x : σ→ℂ) (t : ℝ),
      F (fun s => x s+(t:ℂ)*(y s-x s))=F x+(t:ℂ) • F (y-x))
    (zeroGood : ∀ z, (∀ i ∈ G, f i z≠0) → F z=0) :
    ∀ z, F z=0 := by
  letI : Module ℝ (σ→ℂ) := Module.compHom _ (algebraMap ℝ ℂ)
  intro z
  apply (@inner_self_eq_zero ℂ _ _ _ _).mp
  refine complex_constraint_zero_from_common_real_line_polynomial_witness f
    (fun x => ⟪F z,F x⟫_ℂ) G y hy ?_ ?_ ?_ z
  · intro i x
    obtain ⟨P,hP⟩ := line i x
    exact ⟨P,hP⟩
  · intro x
    refine ⟨Polynomial.C ⟪F z,F x⟫_ℂ+
      Polynomial.X*Polynomial.C ⟪F z,F (y-x)⟫_ℂ,?_⟩
    intro t
    change _=⟪F z,F (fun s => x s+(t:ℂ)*(y s-x s))⟫_ℂ
    rw [affine,inner_add_right,inner_smul_right]
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  · intro x hx
    change ⟪F z,F x⟫_ℂ=0
    rw [zeroGood x hx,inner_zero_right]

#print axioms affine_vector_zero_from_real_generic_lines

/-- The source's pointwise two-sided old-fiber corrections globalize
to a single linear change of inner second representatives. They
annihilate both residual Gram maps for every complementary first
input, including the nongeneric ones. -/
theorem actual_generic_two_sided_inner_shifts_become_fixed_linear
    {A B E E' T σ n m ι : Type}
    [Fintype σ] [Fintype n] [Fintype m]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [AddCommGroup T] [Module ℂ T]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U H : Submodule ℂ A) (comp : IsCompl U H)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis σ ℂ H) (v : Basis n ℂ (zeroFiber C U)) (w : Basis m ℂ E)
    (inc : T →ₗ[ℂ] B) (hdis : ∀ t, inc t ∈ zeroFiber C U → t=0)
    (f : ι → (σ→ℂ) → ℝ) (G : Finset ι) (y : σ→ℂ) (hy : ∀ i ∈ G, f i y≠0)
    (line : ∀ i (x : σ→ℂ), ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t =
      f i (fun s => x s+(t:ℂ)*(y s-x s)))
    (injGood : ∀ z, (∀ i ∈ G, f i z≠0) →
      Function.Injective (fun s : zeroFiber C U => C (e.equivFun.symm z) s)) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    let N (h : H) : B →ₗ[ℂ] E := (LinearMap.id - S.subtype.comp S.orthogonalProjection.toLinearMap).comp (C h)
    let Np (h : H) : B →ₗ[ℂ] E' := (LinearMap.id - Sp.subtype.comp Sp.orthogonalProjection.toLinearMap).comp (Cp h)
    (∀ z, (∀ i ∈ G, f i z≠0) → ∀ t : T, ∃ s : zeroFiber C U,
      N (e.equivFun.symm z) (inc t-(s:B))=0 ∧
      Np (e.equivFun.symm z) (inc t-(s:B))=0) →
    ∃ shift : T →ₗ[ℂ] zeroFiber C U,
      Function.Injective (inc-(zeroFiber C U).subtype.comp shift) ∧
      ∀ h : H, ∀ t : T, N h (inc t-(shift t:B))=0 ∧ Np h (inc t-(shift t:B))=0 := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  let N₀ : E →ₗ[ℂ] E := LinearMap.id-S.subtype.comp S.orthogonalProjection.toLinearMap
  let Np₀ : E' →ₗ[ℂ] E' := LinearMap.id-Sp.subtype.comp Sp.orthogonalProjection.toLinearMap
  let N (h : H) := N₀.comp (C h)
  let Np (h : H) := Np₀.comp (Cp h)
  change (∀ z, (∀ i ∈ G, f i z≠0) → ∀ t : T, ∃ s : V,
      N (e.equivFun.symm z) (inc t-(s:B))=0 ∧
      Np (e.equivFun.symm z) (inc t-(s:B))=0) → _
  intro sol
  have hN (h : H) (s : V) : N h s=C h s := by
    have hz : S.orthogonalProjection (C h s)=0 :=
      Submodule.orthogonalProjection_eq_zero_iff.mpr (unused_second_image_orthogonal C (fun a b => Cp a b) g U h s.2)
    change C h s-(S.orthogonalProjection (C h s):E)=C h s
    rw [hz]
    simp
  have inj (z : σ→ℂ) (hz : ∀ i ∈ G, f i z≠0) :
      Function.Injective ((N (e.equivFun.symm z)).comp V.subtype) := by
    intro x y h
    apply injGood z hz
    simpa only [LinearMap.comp_apply,Submodule.subtype_apply,hN] using h
  have common (t : T) : ∃ s : V, ∀ h : H, N h (inc t)=N h s := by
    have hSol (z : σ→ℂ) (hz : ∀ i ∈ G, f i z≠0) :
        ∃ s : V, C (e.equivFun.symm z) s=
          C (e.equivFun.symm z) (inc t)-(S.orthogonalProjection (C (e.equivFun.symm z) (inc t)):E) := by
      obtain ⟨s,hs,_⟩ := sol z hz t
      rw [map_sub,sub_eq_zero,hN] at hs
      exact ⟨s,hs.symm⟩
    obtain ⟨s,hs⟩ := actual_residual_generic_pointwise_correction_is_fixed C (fun a b => Cp a b) g
      U H comp htwo e v w (inc t) f G y hy (injGood y hy) line hSol
    exact ⟨s,fun h => by rw [hN]; exact (hs h).symm⟩
  obtain ⟨shift,hzero,shiftInj⟩ := common_inner_representatives_are_linear N V inc
    (e.equivFun.symm y) (inj y hy) hdis common
  refine ⟨shift,shiftInj,?_⟩
  intro h t
  refine ⟨hzero h t,?_⟩
  let q := inc t-(shift t:B)
  let FF (z : σ→ℂ) := Np (e.equivFun.symm z) q
  have good (z : σ→ℂ) (hz : ∀ i ∈ G, f i z≠0) : FF z=0 := by
    obtain ⟨s,hs,hsp⟩ := sol z hz t
    have hh := hzero (e.equivFun.symm z) t
    rw [map_sub,sub_eq_zero] at hs hh
    have hsi : s=shift t := inj z hz (hs.symm.trans hh)
    simpa only [FF,q,hsi] using hsp
  obtain ⟨pSub,pSmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b => Cp a b) g
  have pZero (b : B) : Cp 0 b=0 := by simpa only [sub_self] using pSub 0 0 b
  have pNeg (a : A) (b : B) : Cp (-a) b= -Cp a b := by simpa only [zero_sub,pZero] using pSub 0 a b
  have pAdd (a z : A) (b : B) : Cp (a+z) b=Cp a b+Cp z b := by
    simpa only [sub_neg_eq_add,pNeg] using pSub a (-z) b
  have aFF (z : σ→ℂ) (r : ℝ) :
      FF (fun i => z i+(r:ℂ)*(y i-z i))=FF z+(r:ℂ) • FF (y-z) := by
    change FF (z+(r:ℂ) • (y-z))=_
    change Np₀ (Cp (e.equivFun.symm (z+(r:ℂ) • (y-z))) q)=_
    rw [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,pAdd,pSmul,map_add,map_smul]
    have hstar : star (r:ℂ)=(r:ℂ) := by simp [Complex.star_def]
    rw [hstar]
    rfl
  have out := affine_vector_zero_from_real_generic_lines FF f G y hy line aFF good (e.equivFun h)
  simpa only [FF,q,LinearEquiv.symm_apply_apply] using out

#print axioms actual_generic_two_sided_inner_shifts_become_fixed_linear
end PPTRank
