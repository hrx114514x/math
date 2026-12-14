import Suite.RankV10PrimedAntilinear
import Suite.RankV10AbstractGramCone

open scoped Matrix InnerProductSpace
namespace PPTRank

/-- Reverse a real PPT crossed Gram realization. Complex conjugation in
the stipulated first basis makes the old primed Gram family complex-linear
again and produces the literal partial-first-transpose matrix. The rank of
every opposite slice, and both full support conditions, transfer. -/
theorem reverse_crossed_gram_with_paired_slice_ranks
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullB : ∀ b, (∀ a, C a b = 0) → b = 0)
    (e : Basis I ℂ A) (f : Basis J ℂ B) :
    ∃ (D : A →ₗ[ℂ] B →ₗ[ℂ] E') (Dp : A → B →ₗ[ℂ] E),
      CrossGram (fun a b => D a b) (fun a b => Dp a b) ∧
      (∀ a, (∀ b, D a b = 0) → a = 0) ∧
      (∀ b, (∀ a, D a b = 0) → b = 0) ∧
      (∀ b, Module.finrank ℂ (LinearMap.range (D.flip b)) =
        Module.finrank ℂ (LinearMap.range (C.flip b))) ∧
      (∀ i b, D (e i) b = Cp (e i) b) ∧
      partialFirst (actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2))) =
        actualGramMatrix (fun ij : I × J => D (e ij.1) (f ij.2)) := by
  classical
  let R := e.equivFun
  let cc (a : A) : A := R.symm (fun i => star (R a i))
  have ce (a : A) (i : I) : R (cc a) i = star (R a i) :=
    congrFun (R.apply_symm_apply _) i
  have cadd (a z : A) : cc (a+z) = cc a + cc z := by
    apply R.injective
    funext i
    simp only [map_add,Pi.add_apply,ce,star_add]
  have csmul (t : ℂ) (a : A) : cc (t • a) = star t • cc a := by
    apply R.injective
    funext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,ce,star_mul,mul_comm]
  have ccc (a : A) : cc (cc a) = a := by
    apply R.injective
    funext i
    simp only [ce, star_star]
  have cbas (i : I) : cc (e i) = e i := by
    apply R.injective
    funext j
    rw [ce]
    simp only [R,e.equivFun_self]
    split <;> simp
  obtain ⟨hsub,hsmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b => Cp a b) g
  have hz (b : B) : Cp 0 b = 0 := by
    simpa only [sub_self] using hsub (0:A) 0 b
  have hneg (a : A) (b : B) : Cp (-a) b = - Cp a b := by
    simpa only [zero_sub,hz] using hsub (0:A) a b
  have hadd (a z : A) (b : B) : Cp (a+z) b = Cp a b + Cp z b := by
    simpa only [sub_neg_eq_add,hneg] using hsub a (-z) b
  let D : A →ₗ[ℂ] B →ₗ[ℂ] E' := {
    toFun := fun a => Cp (cc a)
    map_add' a z := by
      ext b
      change Cp (cc (a+z)) b = Cp (cc a) b + Cp (cc z) b
      rw [cadd,hadd]
    map_smul' t a := by
      ext b
      change Cp (cc (t • a)) b = t • Cp (cc a) b
      rw [csmul,hsmul,star_star]
  }
  let Dp := fun a => C (cc a)
  have cc0 : cc 0 = 0 := by
    have h := csmul 0 (0:A)
    simpa only [zero_smul,star_zero] using h
  refine ⟨D,Dp,?_,?_,?_,?_,?_,?_⟩
  · intro a z b w
    exact (g (cc z) (cc a) b w).symm
  · intro a ha
    have h : cc a = 0 := fullA _ fun b => (paired_zeros g (cc a) b).mpr (ha b)
    rw [← ccc a,h,cc0]
  · intro b hb
    apply fullB b
    intro a
    apply (paired_zeros g a b).mpr
    have ht : Cp (cc (cc a)) b = 0 := hb (cc a)
    rwa [ccc] at ht
  · intro b
    let K := LinearMap.ker (D.flip b)
    let K' := LinearMap.ker (C.flip b)
    have hk (a : A) : a ∈ K ↔ cc a ∈ K' := (paired_zeros g (cc a) b).symm
    let F : K ≃+ K' := {
      toFun := fun a => ⟨cc a,(hk a).mp a.2⟩
      invFun := fun a => ⟨cc a,(hk (cc a)).mpr (by rw [ccc]; exact a.2)⟩
      left_inv := fun a => Subtype.ext (ccc a)
      right_inv := fun a => Subtype.ext (ccc a)
      map_add' := fun a c => Subtype.ext (cadd a c)
    }
    have ht : Function.Bijective (star : ℂ → ℂ) := star_involutive.bijective
    have he : Module.rank ℂ K = Module.rank ℂ K' :=
      rank_eq_of_equiv_equiv (star : ℂ → ℂ) F ht (fun r a => Subtype.ext (csmul r a))
    have hf : Module.finrank ℂ K = Module.finrank ℂ K' :=
      congrArg Cardinal.toNat he
    have hD := (D.flip b).finrank_range_add_finrank_ker
    have hC := (C.flip b).finrank_range_add_finrank_ker
    change Module.finrank ℂ (LinearMap.range (D.flip b)) + Module.finrank ℂ K = _ at hD
    change Module.finrank ℂ (LinearMap.range (C.flip b)) + Module.finrank ℂ K' = _ at hC
    omega
  · intro i b
    change Cp (cc (e i)) b = _
    rw [cbas]
  · apply Matrix.ext
    intro i j
    change ⟪C (e j.1) (f i.2),C (e i.1) (f j.2)⟫_ℂ =
      ⟪Cp (cc (e i.1)) (f i.2),Cp (cc (e j.1)) (f j.2)⟫_ℂ
    rw [cbas,cbas]
    exact (g (e i.1) (e j.1) (f i.2) (f j.2)).symm

#print axioms reverse_crossed_gram_with_paired_slice_ranks
end PPTRank
