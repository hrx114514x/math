import Suite.RankV10PrimedAntilinear
import Suite.RankV10AbstractGramCone

open scoped Matrix InnerProductSpace
namespace PPTRank

/-- Reverse a real PPT crossed Gram realization. Complex conjugation in
the stipulated first basis makes the old primed Gram family complex-linear
again and produces the *literal* partial-first-transpose matrix. -/
theorem reverse_crossed_gram_for_partial_first
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ b, (∀ a, C a b = 0) → b = 0)
    (e : Basis I ℂ A) (f : Basis J ℂ B) :
    ∃ (D : A →ₗ[ℂ] B →ₗ[ℂ] E') (Dp : A → B →ₗ[ℂ] E),
      CrossGram (fun a b => D a b) (fun a b => Dp a b) ∧
      (∀ b, (∀ a, D a b = 0) → b = 0) ∧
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
  refine ⟨D,Dp,?_,?_,?_⟩
  · intro a z b w
    exact (g (cc z) (cc a) b w).symm
  · intro b hb
    apply fullB b
    intro a
    apply (paired_zeros g a b).mpr
    have ht : Cp (cc (cc a)) b = 0 := hb (cc a)
    rwa [ccc] at ht
  · apply Matrix.ext
    intro i j
    change ⟪C (e j.1) (f i.2),C (e i.1) (f j.2)⟫_ℂ =
      ⟪Cp (cc (e i.1)) (f i.2),Cp (cc (e j.1)) (f j.2)⟫_ℂ
    rw [cbas,cbas]
    exact (g (e i.1) (e j.1) (f i.2) (f j.2)).symm

#print axioms reverse_crossed_gram_for_partial_first
end PPTRank
