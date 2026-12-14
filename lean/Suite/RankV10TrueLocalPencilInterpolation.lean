import Suite.RankV10OriginalThreeD
import Suite.RankInterpolation
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- The crossed mixed equations supply the exact neighbor
interpolation datum. Once the geometric normal covector cuts out the
orthogonality to the neighboring fiber, the projected added row and
the selected pencil row are proportional at that parameter. -/
theorem crossed_neighbor_covector_test_gives_interpolation_value
    {A B E E' P J : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup P] [Module ℂ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (h : A) (p : P →ₗ[ℂ] B) (b : J → B)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E') (L : Submodule ℂ E)
    (old : ∀ (a : U) j, C a (b j) ∈ S)
    (oldp : ∀ (a : U) x, Cp a (p x) ∈ Sp)
    (Up Vp : P →ₗ[ℂ] E) (ell : E →ₗ[ℂ] ℂ) (t : ℂ)
    (oldTwo : ∀ a : U, ∃ c d : ℂ, ∀ x, C a (p x)=c • Up x+d • Vp x)
    (rec : ∀ x, ell (Up x) = -t*ell (Vp x))
    (oldOnFiber : ∀ (a : U) x, C a (p x) ∈ L)
    (newOnFiber : ∀ x, S.orthogonalProjectionFn (C h (p x))∈L)
    (normal : ∀ v∈L, ell v=0 ↔ ∀ (a : U) j, ⟪v,C a (b j)⟫_ℂ=0)
    (pFam : ∀ j, Sp.orthogonalProjectionFn (Cp h (b j)) ∈
      Submodule.span ℂ {w | ∃ (a : U) (k : J), w=Cp a (b k)})
    (nv : ∃ x, ell (Vp x)≠0) :
    ∃ c : ℂ, ∀ x, ell (S.orthogonalProjectionFn (C h (p x)))=c*ell (Vp x) := by
  classical
  let D : P →ₗ[ℂ] E := ((S.subtype.comp S.orthogonalProjection.toLinearMap).comp (C h)).comp p
  let v := ell.comp Vp
  let d := ell.comp D
  have hker (x : P) (hx : v x=0) : d x=0 := by
    have hOldAll (a a' : U) (j : J) : ⟪C a (p x),C a' (b j)⟫_ℂ=0 := by
      apply ((normal _ (oldOnFiber a x)).mp ?_) a' j
      obtain ⟨c,d,he⟩ := oldTwo a
      change ell (Vp x)=0 at hx
      rw [he,map_add,map_smul,map_smul,rec,hx,mul_zero,smul_zero,smul_zero,add_zero]
    have hspan (a : U) (j : J) :
        ⟪Cp a (p x),Sp.orthogonalProjectionFn (Cp h (b j))⟫_ℂ=0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (pFam j)
      · rintro _ ⟨a',k,rfl⟩
        change ⟪Cp a (p x),Cp a' (b k)⟫_ℂ=0
        rw [g]
        exact hOldAll a' a k
      · simp
      · intro z y _ _ hz hy; simp [inner_add_right,hz,hy]
      · intro c z _ hz; simp [inner_smul_right,hz]
    apply (normal _ (newOnFiber x)).mpr
    intro a j
    have hs := (Submodule.mem_orthogonal S _).mp
      (Submodule.sub_orthogonalProjection_mem_orthogonal (C h (p x))) (C a (b j)) (old a j)
    have hsp := (Submodule.mem_orthogonal Sp _).mp
      (Submodule.sub_orthogonalProjection_mem_orthogonal (Cp h (b j))) (Cp a (p x)) (oldp a x)
    change ⟪C a (b j),C h (p x)-S.orthogonalProjectionFn (C h (p x))⟫_ℂ=0 at hs
    change ⟪Cp a (p x),Cp h (b j)-Sp.orthogonalProjectionFn (Cp h (b j))⟫_ℂ=0 at hsp
    rw [inner_sub_right,sub_eq_zero] at hs hsp
    rw [hspan a j] at hsp
    have hh := g a h (p x) (b j)
    rw [hsp] at hh
    rw [←inner_conj_symm,←hs,←inner_conj_symm,←hh]
    simp
  obtain ⟨x,hx⟩ := nv
  have hv : v x≠0 := hx
  let y := (v x)⁻¹ • x
  have hy : v y=1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  refine ⟨d y,?_⟩
  intro z
  have hz : v (z-v z • y)=0 := by
    rw [map_sub,map_smul,hy,smul_eq_mul,mul_one,sub_self]
  have H := hker _ hz
  rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul,mul_comm] at H
  exact H

#print axioms crossed_neighbor_covector_test_gives_interpolation_value

/-- The actual pencil normal recursion makes the coefficient map of
the second pencil column an isomorphism onto degrees < k. This
constructs the monomial basis required by local interpolation rather
than postulating it. -/
theorem pencil_normal_recursion_constructs_monomial_source_basis
    {B E : Type*} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (k : ℕ) (dimB : Module.finrank ℂ B=k)
    (f : E →ₗ[ℂ] Polynomial ℂ) (hf : Function.Injective f)
    (U V : B →ₗ[ℂ] E) (hV : Function.Injective V)
    (deg : ∀ e, (f e).natDegree≤k)
    (rec : ∀ x, f (U x)= -Polynomial.X*f (V x)) :
    ∃ b : Basis (Fin k) ℂ B,
      (∀ i, f (V (b i))=(Polynomial.X:Polynomial ℂ)^(i:ℕ)) ∧
      ∀ i, f (U (b i))= -Polynomial.X*(Polynomial.X:Polynomial ℂ)^(i:ℕ) := by
  classical
  let T : B →ₗ[ℂ] (Fin k→ℂ) :=
    LinearMap.pi fun i => (Polynomial.lcoeff ℂ i.1).comp (f.comp V)
  have hcoeff (x : B) (i : Fin k) : T x i=(f (V x)).coeff i := rfl
  have vanish (x : B) (n : ℕ) (hn : k≤n) : (f (V x)).coeff n=0 := by
    by_cases H : f (V x)=0
    · simp [H]
    · have h := deg (U x)
      rw [rec,neg_mul,Polynomial.natDegree_neg,Polynomial.natDegree_X_mul H] at h
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hinj : Function.Injective T := by
    intro x y h
    apply hV
    apply hf
    apply Polynomial.ext
    intro n
    by_cases hn : n<k
    · exact congrFun h ⟨n,hn⟩
    · rw [vanish x n (by omega),vanish y n (by omega)]
  have hdim : Module.finrank ℂ B=Module.finrank ℂ (Fin k→ℂ) := by
    rw [dimB,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let E := LinearEquiv.ofBijective T ⟨hinj,hsurj⟩
  let b := (Pi.basisFun ℂ (Fin k)).map E.symm
  have hMono (i : Fin k) : f (V (b i))=(Polynomial.X:Polynomial ℂ)^(i:ℕ) := by
    apply Polynomial.ext
    intro n
    by_cases hn : n<k
    · let j : Fin k := ⟨n,hn⟩
      have h := congrFun (E.apply_symm_apply (Pi.basisFun ℂ (Fin k) i)) j
      change (f (V (b i))).coeff n=(Pi.basisFun ℂ (Fin k) i) j at h
      rw [h,Pi.basisFun_apply,Pi.single_apply,Polynomial.coeff_X_pow]
      by_cases he : i=j
      · simp [he,j]
      · have hne : (i:ℕ)≠n := fun H => he (Fin.ext H)
        simp [he,Ne.symm he,hne,Ne.symm hne]
    · have hne : (i:ℕ)≠n := by omega
      rw [vanish _ _ (by omega),Polynomial.coeff_X_pow,if_neg (Ne.symm hne)]
  exact ⟨b,hMono,fun i => by rw [rec,hMono]⟩

#print axioms pencil_normal_recursion_constructs_monomial_source_basis

/-- Once the actual normal covectors yield the proportional neighbor
tests, local rigidity follows with *no chosen monomial basis premise*.
The source's k+2 neighbor cardinality remains explicit. -/
theorem actual_pencil_local_rigidity_from_neighbor_covectors
    {B E : Type*} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (k : ℕ) (hk : 1≤k) (dimB : Module.finrank ℂ B=k)
    (f : E →ₗ[ℂ] Polynomial ℂ) (hf : Function.Injective f)
    (U V D : B →ₗ[ℂ] E) (hV : Function.Injective V)
    (deg : ∀ e, (f e).natDegree≤k)
    (rec : ∀ x, f (U x)= -Polynomial.X*f (V x))
    (neighbors : Finset ℂ) (card : k+2≤neighbors.card)
    (test : ∀ t ∈ neighbors, ∃ c : ℂ, ∀ x : B,
      (f (D x)).eval t=c*(f (V x)).eval t) :
    ∃ a b : ℂ, D=a • U+b • V := by
  obtain ⟨b,hv,hu⟩ := pencil_normal_recursion_constructs_monomial_source_basis k dimB f hf U V hV deg rec
  apply map_in_pencil_of_neighbor_values hk b f hf U V D neighbors card hv
  · intro i; rw [hu,hv]
  · intro i; exact deg (D (b i))
  · intro t ht
    obtain ⟨c,hc⟩ := test t ht
    refine ⟨c,fun i => ?_⟩
    rw [hc,hv,Polynomial.eval_pow,Polynomial.eval_X]

#print axioms actual_pencil_local_rigidity_from_neighbor_covectors

end PPTRank
