import Suite.RankV10ProjectedComponentLeadingPencil
import Mathlib.LinearAlgebra.Dimension.LinearMap

namespace PPTRank
set_option maxHeartbeats 1900000

/-- Canonical pivot normal form for one actual slice. Both linear
equivalences retain the exact kernel and quotient coordinate maps
used in the first-order normal pencil. -/
theorem actual_slice_has_kernel_range_quotient_splittings
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    (T : B →ₗ[ℂ] F) :
    let R := LinearMap.range T
    let K := LinearMap.ker T
    ∃ (b : (R × K) ≃ₗ[ℂ] B) (f : (R × (F ⧸ R)) ≃ₗ[ℂ] F),
      (∀ k : K, b (0,k) = k) ∧ (∀ r : R, f (r,0) = r) ∧
      (∀ z : F, (f.symm z).2 = R.mkQ z) ∧
      (∀ r k, T (b (r,k)) = f (r,0)) := by
  classical
  dsimp only
  let R := LinearMap.range T
  let K := LinearMap.ker T
  let Q := F ⧸ R
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨j,hj⟩ := R.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr R.mkQ_surjective)
  have hgg (r : R) : T.rangeRestrict (g r) = r := DFunLike.congr_fun hg r
  have hjj (q : Q) : R.mkQ (j q) = q := DFunLike.congr_fun hj q
  let gb : R × K →ₗ[ℂ] B := g.coprod K.subtype
  let jf : R × Q →ₗ[ℂ] F := R.subtype.coprod j
  have gbT (r : R) (k : K) : T (gb (r,k)) = r := by
    change T (g r + (k:B)) = _
    rw [map_add,LinearMap.mem_ker.mp k.2,add_zero]
    exact congrArg Subtype.val (hgg r)
  have jfQ (r : R) (q : Q) : R.mkQ (jf (r,q)) = q := by
    change R.mkQ ((r:F)+j q) = q
    have hr : R.mkQ (r:F) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr r.2
    rw [map_add,hr,zero_add,hjj]
  let b : (R × K) ≃ₗ[ℂ] B := LinearEquiv.ofBijective gb (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      rintro ⟨r,k⟩ h
      have hr : r = 0 := Subtype.ext (by change (r:F) = 0; rw [← gbT r k,h,map_zero])
      subst r
      change g 0+(k:B) = 0 at h
      rw [map_zero,zero_add] at h
      have hk : (k:B) = 0 := h
      exact Prod.ext rfl (Subtype.ext hk)
    · intro z
      let r := T.rangeRestrict z
      have hK : z-g r ∈ K := by
        change T (z-g r) = 0
        rw [map_sub,sub_eq_zero]
        exact (congrArg Subtype.val (hgg r)).symm
      refine ⟨(r,⟨z-g r,hK⟩),?_⟩
      change g r + (z-g r) = z
      abel)
  let f : (R × Q) ≃ₗ[ℂ] F := LinearEquiv.ofBijective jf (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      rintro ⟨r,q⟩ h
      have hq : q = 0 := by rw [← jfQ r q,h,map_zero]
      subst q
      change (r:F)+j 0 = 0 at h
      rw [map_zero,add_zero] at h
      have hr : (r:F) = 0 := h
      exact Prod.ext (Subtype.ext hr) rfl
    · intro z
      let q := R.mkQ z
      have hR : z-j q ∈ R := by
        apply (Submodule.Quotient.mk_eq_zero R).mp
        change R.mkQ (z-j q) = 0
        rw [map_sub,hjj,sub_self]
      refine ⟨(⟨z-j q,hR⟩,q),?_⟩
      change z-j q+j q = z
      abel)
  have hf (r : R) : f (r,0) = r := by
    change (r:F)+j 0 = r
    simp
  refine ⟨b,f,?_,hf,?_,?_⟩
  · intro k
    change g 0+(k:B) = k
    simp
  · intro z
    have he := (jfQ (f.symm z).1 (f.symm z).2).symm
    change _ = R.mkQ (f (f.symm z)) at he
    rwa [LinearEquiv.apply_symm_apply] at he
  · intro r k
    exact (gbT r k).trans (hf r).symm

#print axioms actual_slice_has_kernel_range_quotient_splittings
end PPTRank
