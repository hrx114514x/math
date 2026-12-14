import Suite.GlueSeedEdge
import Suite.Glue55ExtremeSupport

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def pureOuter {I : Type*} (z : I → ℂ) : Matrix I I ℂ :=
  fun i j => z i * star (z j)

theorem pureOuter_psd (z : I → ℂ) : (pureOuter z).PosSemidef := by
  let L : Matrix I Unit ℂ := fun i _ => z i
  have he : L*Lᴴ = pureOuter z := by
    ext i j
    simp [Matrix.mul_apply, L, pureOuter]
  rw [← he]
  exact Matrix.posSemidef_self_mul_conjTranspose L

theorem psd_finset_sum {J : Type*} [Fintype J] {K : Type*}
    (s : Finset K) (M : K → Matrix J J ℂ) (h : ∀ k ∈ s, (M k).PosSemidef) :
    (∑ k ∈ s, M k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pureVec_in_range {J : Type*} [Fintype J] [DecidableEq J] (z : J → ℂ) :
    z ∈ LinearMap.range (pureOuter z).mulVecLin := by
  classical
  by_cases hz : z=0
  · simp [hz]
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have hs : star (z i) ≠ 0 := by simpa using hi
  apply LinearMap.mem_range.mpr
  refine ⟨Pi.single i ((star (z i))⁻¹), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single]
  funext j
  change (z j * star (z i)) * (star (z i))⁻¹ = z j
  rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]

theorem seed_summand_range (S : Matrix I I ℂ) (u : Matrix I Unit ℂ)
    (w : Matrix Unit I ℂ) (hu : w*u=1)
    (Y Z : Matrix (I ⊕ I) (I ⊕ I) ℂ) (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hsum : Y+Z=seed S u) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.range (seed S u).mulVecLin := by
  let L : Matrix (I ⊕ I) (I ⊕ Unit) ℂ := Matrix.fromBlocks 1 0 Sᴴ u
  let W : Matrix (I ⊕ Unit) (I ⊕ I) ℂ := Matrix.fromBlocks 1 0 (-(w*Sᴴ)) w
  have hW : W*L=1 := by
    simp [W,L,hu, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hf : seed S u = L * Lᴴ := by
    simp [L, seed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]
  have hWt : Lᴴ*Wᴴ=1 := by
    rw [← Matrix.conjTranspose_mul, hW, Matrix.conjTranspose_one]
  have hzero : (1-L*W)*(Y+Z)=0 := by
    rw [hsum,hf]
    simp only [sub_mul,one_mul, ← Matrix.mul_assoc (L*W), Matrix.mul_assoc L W,
      hW,Matrix.mul_one,sub_self]
  have hYZ := Glue55.psd_summand_left_zero hY hZ _ hzero
  have hfix : (L*W)*Y=Y := by
    rw [sub_mul,one_mul,sub_eq_zero] at hYZ
    exact hYZ.symm
  intro v hv
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hv
  apply LinearMap.mem_range.mpr
  refine ⟨(Wᴴ*W*Y) *ᵥ x, ?_⟩
  simp only [Matrix.mulVecLin_apply,hf, Matrix.mulVec_mulVec]
  have hh : (L * Lᴴ)*(Wᴴ*W*Y) = Y := by
    calc
      _ = L*(Lᴴ*Wᴴ)*W*Y := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hWt, Matrix.mul_one, hfix]
  rw [hh]

theorem product_outer_pt (a b : ℂ) (z : I → ℂ) :
    ptFirst (pureOuter (productVec a b z)) =
      pureOuter (productVec (star a) (star b) z) := by
  ext (i | i) (j | j) <;>
    simp only [ptFirst, pureOuter, productVec, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul, star_mul', star_star] <;> ring

theorem ptFirst_sum {K : Type*} (s : Finset K)
    (Z : K → Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    ptFirst (∑ i ∈ s, Z i) = ∑ i ∈ s, ptFirst (Z i) := by
  ext (i | i) (j | j) <;>
    simp only [ptFirst, Matrix.sum_apply]

/-- Entanglement of every one of the original 2×N shift seeds, not just of a
finite selection: no sum of unnormalized pure product projectors equals it. -/
theorem shift_seed_not_separable (n : ℕ) (hn : 3≤n) :
    ¬ ∃ (m : ℕ) (a b : Fin m → ℂ) (z : Fin m → Fin (n+1) → ℂ),
      seed (shift n) (uCol n) = ∑ j, pureOuter (productVec (a j) (b j) (z j)) := by
  classical
  rintro ⟨m,a,b,z,he⟩
  let Q (j : Fin m) := pureOuter (productVec (a j) (b j) (z j))
  have vanishes (j : Fin m) : Q j=0 := by
    let T := ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j, Q k
    have ht : Q j+T = seed (shift n) (uCol n) := by
      rw [he]
      exact Finset.add_sum_erase _ Q (Finset.mem_univ j)
    have hQ : (Q j).PosSemidef := pureOuter_psd _
    have hT : T.PosSemidef := by
      dsimp [T]
      exact psd_finset_sum _ _ (fun k _ => pureOuter_psd _)
    have hQt : (ptFirst (Q j)).PosSemidef := by
      dsimp [Q]
      rw [product_outer_pt]
      exact pureOuter_psd _
    have hTt : (ptFirst T).PosSemidef := by
      dsimp [T]
      rw [ptFirst_sum]
      exact psd_finset_sum _ _ fun k _ => by
        dsimp [Q]
        rw [product_outer_pt]
        exact pureOuter_psd _
    have hptt : ptFirst (Q j)+ptFirst T = seed (shift n)ᴴ (vCol n) := by
      have hpt := congrArg ptFirst ht
      have hadd : ptFirst (Q j+T) = ptFirst (Q j)+ptFirst T := by
        ext (i | i) (k | k) <;> rfl
      rwa [hadd,seed_pt_formula _ _ _ (shift_balance n (by omega))] at hpt
    have hp : productVec (a j) (b j) (z j) ∈ LinearMap.range
        (seed (shift n) (uCol n)).mulVecLin :=
      seed_summand_range _ _ _ (u_leftInv n) _ _ hQ hT ht (pureVec_in_range _)
    have hpt : productVec (star (a j)) (star (b j)) (z j) ∈ LinearMap.range
        (ptFirst (seed (shift n) (uCol n))).mulVecLin := by
      rw [seed_pt_formula _ _ _ (shift_balance n (by omega))]
      apply seed_summand_range _ _ _ (v_leftInv n) _ _ hQt hTt hptt
      change _ ∈ LinearMap.range (ptFirst (pureOuter _)).mulVecLin
      rw [product_outer_pt]
      exact pureVec_in_range _
    have hz := shift_seed_no_matched_product n hn (a j) (b j) (z j) hp hpt
    dsimp [Q]
    rw [hz]
    ext i j
    simp [pureOuter]
  have hz : seed (shift n) (uCol n) = 0 := he.trans (Finset.sum_eq_zero fun i _ => vanishes i)
  have h := congrArg (fun M : Matrix _ _ ℂ => M (.inl 0) (.inl 0)) hz
  simp [seed] at h

#print axioms shift_seed_not_separable
end LeanSuite.GlueSeed
