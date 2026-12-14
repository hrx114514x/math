import Suite.RankV10FiniteZeroRectangles
import Suite.RankV10ProjectiveLineAvoidsFinite

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2300000

/-- Extract a genuine affine chart containing every actual old zero
direction, with a deduplicated finite coordinate list and injection
along its entire projective line at infinity. -/
theorem actual_old_zero_directions_have_finite_affine_chart
    {A B E E' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (L : A →ₗ[ℂ] ℂ) (x₀ : A) (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L)
      (t : Finset (Fin 2 → ℂ)),
      L x₀ = 1 ∧
      (∀ a b, a ≠ 0 → b ≠ 0 → L a = 0 → C a b ≠ 0) ∧
      (∀ z, z ∈ t ↔ ∃ y, y ≠ 0 ∧ C (x₀ + (d z : A)) y = 0) := by
  classical
  obtain ⟨t,ht,hrect⟩ := three_dimensional_gram_product_zeros_finite_rectangles C Cp g hA htwo
  have ht0 (x : A) (hx : x ∈ t) : x ≠ 0 := by
    intro h
    have he := (ht x hx).1
    simp [h] at he
  obtain ⟨L,hL,hd,hLne⟩ := projective_line_avoids_finite_points hA t ht0
  obtain ⟨w,hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext h)
  let x₀ := (L w)⁻¹ • w
  have hx₀ : L x₀ = 1 := by simp [x₀,hw]
  let e := Module.finBasisOfFinrankEq ℂ (LinearMap.ker L) hd
  let d := e.equivFun.symm
  let lift' (a : A) : LinearMap.ker L :=
    if ha : L a = 0 then 0 else ⟨(L a)⁻¹ • a - x₀,by
      change L ((L a)⁻¹ • a - x₀) = 0
      rw [map_sub,map_smul,smul_eq_mul,inv_mul_cancel₀ ha,hx₀,sub_self]⟩
  let z (a : A) := d.symm (lift' a)
  have hz (a : A) (ha : L a ≠ 0) : x₀ + (d (z a) : A) = (L a)⁻¹ • a := by
    change x₀ + ((d (d.symm (lift' a))) : A) = _
    rw [LinearEquiv.apply_symm_apply]
    simp only [lift',dif_neg ha]
    abel
  refine ⟨L,x₀,d,t.image z,hx₀,?_,?_⟩
  · intro a b ha hb hla h
    obtain ⟨v,hv,hspan,_⟩ := (hrect a b ha hb).mp h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hspan
    have hr' : r ≠ 0 := by intro H; exact ha (by simpa [H] using hr.symm)
    rw [← hr,map_smul,smul_eq_mul] at hla
    exact (mul_ne_zero hr' (hLne v hv)) hla
  · intro s
    constructor
    · intro hs
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨y,hy,h⟩ := (ht v hv).2
      refine ⟨y,hy,?_⟩
      rw [hz v (hLne v hv),map_smul,LinearMap.smul_apply,h,smul_zero]
    · rintro ⟨y,hy,h⟩
      have hf : L (x₀+(d s : A)) = 1 := by
        rw [map_add,hx₀,show L (d s : A) = 0 from (d s).2,add_zero]
      have hne : x₀+(d s : A) ≠ 0 := by intro hn; rw [hn,map_zero] at hf; exact zero_ne_one hf
      obtain ⟨v,hv,hspan,_⟩ := (hrect _ y hne hy).mp h
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hspan
      have hrv : r * L v = 1 := by rw [← smul_eq_mul,← map_smul,hr,hf]
      have hinv : (L v)⁻¹ = r := by
        apply (eq_div_iff (hLne v hv)).mpr at hrv
        simpa [one_div] using hrv.symm
      refine Finset.mem_image.mpr ⟨v,hv,?_⟩
      apply d.injective
      apply Subtype.ext
      apply add_left_cancel (a := x₀)
      rw [hz v (hLne v hv),hinv,hr]

#print axioms actual_old_zero_directions_have_finite_affine_chart
end PPTRank
