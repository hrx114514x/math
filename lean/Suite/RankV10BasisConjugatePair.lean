import Suite.RankV10ReverseCrossedRank

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2100000

/-- Any reversed complex-linear family agreeing on the given first
basis pairs actual product zeros by the corresponding coefficient
conjugation. No selection of a hidden reversed map is needed. -/
theorem reversed_basis_agreement_gives_antilinear_zero_pair
    {A B E E' I : Type*} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (e : Basis I ℂ A) (D : A →ₗ[ℂ] B →ₗ[ℂ] E')
    (hD : ∀ i b, D (e i) b = Cp (e i) b) :
    ∃ cc : A → A, (∀ a z, cc (a+z)=cc a+cc z) ∧
      (∀ (r : ℂ) a, cc (r • a)=star r • cc a) ∧ Function.Involutive cc ∧
      ∀ a b, D (cc a) b = 0 ↔ C a b = 0 := by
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
  have hz (b : B) : Cp 0 b = 0 := by simpa only [sub_self] using hsub (0:A) 0 b
  have hneg (a : A) (b : B) : Cp (-a) b = - Cp a b := by
    simpa only [zero_sub,hz] using hsub (0:A) a b
  have hadd (a z : A) (b : B) : Cp (a+z) b = Cp a b + Cp z b := by
    simpa only [sub_neg_eq_add,hneg] using hsub a (-z) b
  let D' : A →ₗ[ℂ] B →ₗ[ℂ] E' := {
    toFun := fun a => Cp (cc a)
    map_add' := by
      intro a z
      ext b
      change Cp (cc (a+z)) b = Cp (cc a) b + Cp (cc z) b
      rw [cadd,hadd]
    map_smul' := by
      intro t a
      ext b
      change Cp (cc (t • a)) b = t • Cp (cc a) b
      rw [csmul,hsmul,star_star]
  }
  have he : D = D' := e.ext fun i => LinearMap.ext fun b => by
    change D (e i) b = Cp (cc (e i)) b
    rw [cbas,hD]
  refine ⟨cc,cadd,csmul,ccc,?_⟩
  intro a b
  rw [he]
  change Cp (cc (cc a)) b = 0 ↔ C a b = 0
  rw [ccc]
  exact (paired_zeros g a b).symm

#print axioms reversed_basis_agreement_gives_antilinear_zero_pair
end PPTRank
