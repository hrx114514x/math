import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000

/-- In a product-free finite Gram system, an arbitrary row which
factors on the coordinate rectangle must vanish. -/
theorem product_free_gram_factor_row_eq_zero
    {I J E : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : I → J → E)
    (free : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun p : I×J => x p.1*y p.2)≠0 →
      (fun p : I×J => x p.1*y p.2) ∉ LinearMap.range
        (actualGramMatrix (fun p : I×J => C p.1 p.2)).mulVecLin)
    (u : E) (l : I → ℂ) (r : J → ℂ) (row : ∀ i j, ⟪u,C i j⟫_ℂ=l i*r j) :
    ∀ i j, ⟪u,C i j⟫_ℂ=0 := by
  intro i j
  by_contra h
  have hu : u≠0 := fun H => by simp [H] at h
  let t : ℝ := ‖u‖⁻¹
  let v : E := t • u
  have hT : t≠0 := inv_ne_zero (norm_ne_zero_iff.mpr hu)
  have hv : ⟪v,v⟫_ℂ=1 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hn : ‖v‖=1 := by
      rw [show v=t • u by rfl,norm_smul,Real.norm_eq_abs]
      rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
    rw [hn]
    norm_num
  let ll : I → ℂ := fun i => (t:ℂ)*l i
  have hrow (i : I) (j : J) : ⟪v,C i j⟫_ℂ=ll i*r j := by
    change ⟪(t:ℂ) • u,C i j⟫_ℂ=((t:ℂ)*l i)*r j
    have hh : star (t:ℂ)=(t:ℂ) := by simp [Complex.star_def]
    rw [inner_smul_left,starRingEnd_apply,hh,row,mul_assoc]
  have he : ll i*r j≠0 := by
    change (t:ℂ)*l i*r j≠0
    rw [mul_assoc,←row]
    exact mul_ne_zero (by exact_mod_cast hT) h
  obtain ⟨hz,hr⟩ := abstract_product_row_forces_product_in_range C _ rfl v hv ll r hrow
    ⟨i,j,he⟩
  exact free (fun i => star (ll i)) (fun j => star (r j)) hz hr

/-- In the exact mixed crossed equation, a pure second column and a
core with product-free range in each orientation have no mutual
projection terms, even if their old first functionals lie in the
same first span. This is the inner-group separation invoked in the
edge equality proof, independently of its rigidity and saturation steps. -/
theorem actual_product_free_core_and_pure_old_column_mixed_orthogonal
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A → B → E) (Cp : A → B → E') (g : CrossGram C Cp)
    (a : I → A) (b : J → B) (p : B)
    (v : E) (vp : E') (l : I → ℂ) (hl : ∃ i, l i≠0)
    (pure : ∀ i, C (a i) p=l i • v)
    (purep : ∀ i, Cp (a i) p=star (l i) • vp)
    (free : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun q : I×J => x q.1*y q.2)≠0 →
      (fun q : I×J => x q.1*y q.2) ∉ LinearMap.range
        (actualGramMatrix (fun q : I×J => C (a q.1) (b q.2))).mulVecLin)
    (freep : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun q : I×J => x q.1*y q.2)≠0 →
      (fun q : I×J => x q.1*y q.2) ∉ LinearMap.range
        (actualGramMatrix (fun q : I×J => Cp (a q.1) (b q.2))).mulVecLin) :
    ∀ h j, (∀ i, ⟪C h p,C (a i) (b j)⟫_ℂ=0 ∧
                    ⟪Cp h p,Cp (a i) (b j)⟫_ℂ=0) ∧
      ⟪v,C h (b j)⟫_ℂ=0 ∧ ⟪vp,Cp h (b j)⟫_ℂ=0 := by
  have ro (h : A) (i : I) (j : J) :
      ⟪C h p,C (a i) (b j)⟫_ℂ=l i*⟪vp,Cp h (b j)⟫_ℂ := by
    have H := g h (a i) (b j) p
    rw [purep,inner_smul_right] at H
    rw [←inner_conj_symm,←H,starRingEnd_apply,star_mul,star_star,←inner_conj_symm,
      starRingEnd_apply,star_star,mul_comm]
  have rp (h : A) (i : I) (j : J) :
      ⟪Cp h p,Cp (a i) (b j)⟫_ℂ=star (l i)*⟪v,C h (b j)⟫_ℂ := by
    rw [g,pure,inner_smul_left,starRingEnd_apply]
  have hz (h : A) := product_free_gram_factor_row_eq_zero
    (fun i j => C (a i) (b j)) free (C h p) l (fun j => ⟪vp,Cp h (b j)⟫_ℂ) (ro h)
  have hzp (h : A) := product_free_gram_factor_row_eq_zero
    (fun i j => Cp (a i) (b j)) freep (Cp h p) (fun i => star (l i))
    (fun j => ⟪v,C h (b j)⟫_ℂ) (rp h)
  obtain ⟨i,hi⟩ := hl
  intro h j
  have H := hz h i j
  have Hp := hzp h i j
  rw [ro] at H
  rw [rp] at Hp
  exact ⟨fun k => ⟨hz h k j,hzp h k j⟩,
    (mul_eq_zero.mp Hp).resolve_left (by simpa only [star_ne_zero] using hi),
    (mul_eq_zero.mp H).resolve_left hi⟩

#print axioms product_free_gram_factor_row_eq_zero
#print axioms actual_product_free_core_and_pure_old_column_mixed_orthogonal

end PPTRank
