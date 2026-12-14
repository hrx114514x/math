import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic

open scoped Matrix ComplexOrder BigOperators
namespace PPTTiles
abbrev I := Fin 3
abbrev K := Fin 5
abbrev Basis := I × I

def left : K → I → ℚ :=
  ![![1,0,0], ![1,-1,0], ![0,0,1], ![0,1,-1], ![1,1,1]]

def right : K → I → ℚ :=
  ![![1,-1,0], ![0,0,1], ![0,1,-1], ![1,0,0], ![1,1,1]]

def tile (k : K) (i : Basis) : ℚ := left k i.1 * right k i.2

def coeff : K → ℚ := ![1/2, 1/2, 1/2, 1/2, 1/9]

/-- Rational matrix of the rank-four projection onto the orthogonal complement of Tiles. -/
def seed : Matrix Basis Basis ℚ := 1 - Matrix.of (fun i j => ∑ k, coeff k * tile k i * tile k j)

def partialRight {F : Type} (M : Matrix Basis Basis F) : Matrix Basis Basis F :=
  Matrix.of fun i j => M (i.1,j.2) (j.1,i.2)

def partialLeft {F : Type} (M : Matrix Basis Basis F) : Matrix Basis Basis F :=
  Matrix.of fun i j => M (j.1,i.2) (i.1,j.2)

noncomputable def cq : ℚ →+* ℂ := Rat.castHom ℂ

noncomputable def seedC : Matrix Basis Basis ℂ := cq.mapMatrix seed

theorem seed_idempotent : seed * seed = seed := by
  ext i j
  exact (show ∀ i j : Basis, (seed * seed) i j = seed i j from by native_decide) i j

theorem seed_symmetric : seed.transpose = seed := by
  ext i j
  exact (show ∀ i j : Basis, seed j i = seed i j from by native_decide) i j

theorem fixed_rightQ : partialRight seed = seed := by
  ext i j
  exact (show ∀ i j : Basis, partialRight seed i j = seed i j from by native_decide) i j

theorem fixed_leftQ : partialLeft seed = seed := by
  ext i j
  exact (show ∀ i j : Basis, partialLeft seed i j = seed i j from by native_decide) i j

theorem seed_trace : seed.trace = 4 := by native_decide

theorem tiles_killed (k : K) : seed.mulVec (tile k) = 0 := by
  ext i
  exact (show ∀ k : K, ∀ i : Basis, seed.mulVec (tile k) i = 0 from by native_decide) k i

theorem seedC_idempotent : seedC * seedC = seedC := by
  change (cq.mapMatrix seed) * (cq.mapMatrix seed) = cq.mapMatrix seed
  rw [← map_mul, seed_idempotent]

theorem seedC_hermitian : seedCᴴ = seedC := by
  ext i j
  have h := congrArg (fun M : Matrix Basis Basis ℚ => M i j) seed_symmetric
  change seed j i = seed i j at h
  change star (↑(seed j i) : ℂ) = ↑(seed i j)
  rw [h]
  simp

theorem seedC_psd : seedC.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self seedC
  rwa [seedC_hermitian, seedC_idempotent] at h

theorem fixed_right : partialRight seedC = seedC := by
  ext i j
  exact congrArg cq (congrArg (fun M : Matrix Basis Basis ℚ => M i j) fixed_rightQ)

theorem fixed_left : partialLeft seedC = seedC := by
  ext i j
  exact congrArg cq (congrArg (fun M : Matrix Basis Basis ℚ => M i j) fixed_leftQ)

theorem seedC_trace : seedC.trace = 4 := by
  change (∑ i : Basis, cq (seed i i)) = _
  rw [← map_sum]
  change cq seed.trace = 4
  rw [seed_trace, map_ofNat]

theorem seedC_nonzero : seedC ≠ 0 := by
  intro hz
  have h := seedC_trace
  rw [hz, Matrix.trace_zero] at h
  norm_num at h

theorem seedC_PPT : seedC.PosSemidef ∧ (partialRight seedC).PosSemidef ∧
    (partialLeft seedC).PosSemidef ∧ seedC ≠ 0 := by
  simpa only [fixed_right, fixed_left] using ⟨seedC_psd, seedC_psd, seedC_psd, seedC_nonzero⟩

#print axioms seedC_PPT

def side (b : Bool) := if b then left else right

def triple (b : Bool) (i j k : K) : Matrix I I ℚ :=
  Matrix.of fun r c => side b (![i,j,k] r) c

theorem triple_det (b : Bool) (i j k : K)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (triple b i j k).det ≠ 0 := by
  exact (show ∀ b i j k, i ≠ j → i ≠ k → j ≠ k → (triple b i j k).det ≠ 0
    from by native_decide) b i j k hij hik hjk

noncomputable def lin (b : Bool) (k : K) (a : I → ℂ) : ℂ :=
  dotProduct (fun i => cq (side b k i)) a

theorem triple_zero (b : Bool) (i j k : K) (a : I → ℂ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : lin b i a = 0) (hj : lin b j a = 0) (hk : lin b k a = 0) :
    a = 0 := by
  let M := cq.mapMatrix (triple b i j k)
  have hn : M.det ≠ 0 := by
    rw [show M = cq.mapMatrix (triple b i j k) from rfl, ← RingHom.map_det]
    exact (map_ne_zero_iff _ cq.injective).mpr (triple_det b i j k hij hik hjk)
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  funext r
  fin_cases r
  · exact hi
  · exact hj
  · exact hk

noncomputable def tens (a b : I → ℂ) : Basis → ℂ := fun i => a i.1 * b i.2

noncomputable def tileC (k : K) := fun i => cq (tile k i)

theorem tile_factor (k : K) (a b : I → ℂ) :
    dotProduct (tileC k) (tens a b) = lin true k a * lin false k b := by
  simp only [dotProduct, tileC, tile, tens, lin, side, Bool.true_eq_false, Bool.false_eq_true,
    if_false, if_true, map_mul]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem three_same (mask : K → Bool) :
    ∃ b i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ mask i = b ∧ mask j = b ∧ mask k = b := by
  exact (show ∀ mask : K → Bool,
    ∃ b i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ mask i = b ∧ mask j = b ∧ mask k = b
    from by native_decide) mask

/-- The five Tile vectors have no nonzero complex product vector orthogonal to all of them. -/
theorem tiles_unextendible (a b : I → ℂ)
    (h : ∀ k, dotProduct (tileC k) (tens a b) = 0) :
    a = 0 ∨ b = 0 := by
  classical
  let mask : K → Bool := fun k => decide (lin true k a = 0)
  have hz (k : K) : lin true k a = 0 ∨ lin false k b = 0 :=
    mul_eq_zero.mp ((tile_factor k a b).symm.trans (h k))
  have left0 (k : K) (hk : mask k = true) : lin true k a = 0 := by
    simpa [mask] using hk
  have right0 (k : K) (hk : mask k = false) : lin false k b = 0 := by
    exact (hz k).resolve_left (by simpa [mask] using hk)
  obtain ⟨val,i,j,k,hij,hik,hjk,hi,hj,hk⟩ := three_same mask
  cases val
  · exact Or.inr (triple_zero false i j k b hij hik hjk (right0 i hi) (right0 j hj) (right0 k hk))
  · exact Or.inl (triple_zero true i j k a hij hik hjk (left0 i hi) (left0 j hj) (left0 k hk))

#print axioms tiles_unextendible

theorem seedC_kills (k : K) : seedC.mulVec (tileC k) = 0 := by
  funext i
  change ((seed.map cq).mulVec (cq ∘ tile k)) i = (0 : ℂ)
  rw [← RingHom.map_mulVec, tiles_killed, Pi.zero_apply, map_zero]

noncomputable def projector (w : Basis → ℂ) : Matrix Basis Basis ℂ :=
  Matrix.of fun i j => w i * star (w j)

noncomputable def expectation (z : Basis → ℂ) (M : Matrix Basis Basis ℂ) : ℂ :=
  dotProduct (star z) (M.mulVec z)

theorem expectation_projector (z w : Basis → ℂ) :
    expectation z (projector w) =
    star (dotProduct (star w) z) * dotProduct (star w) z := by
  have h (i : Basis) : (projector w).mulVec z i = w i * dotProduct (star w) z := by
    simp only [projector, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ i, star (z i) * ((projector w).mulVec z i)) = _
  simp_rw [h, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem expectation_sum {r : ℕ} (z : Basis → ℂ) (M : Fin r → Matrix Basis Basis ℂ) :
    expectation z (∑ i, M i) = ∑ i, expectation z (M i) := by
  classical
  suffices h : ∀ s : Finset (Fin r), expectation z (∑ i ∈ s, M i) =
      ∑ i ∈ s, expectation z (M i) by exact h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [expectation]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, expectation, Matrix.add_mulVec, dotProduct_add] at *
    rw [ih]

/-- Separability uses finite sums of pure product projectors; positive
coefficients are absorbed into one factor by a square root. -/
def Sep (M : Matrix Basis Basis ℂ) : Prop :=
  ∃ (r : ℕ) (a b : Fin r → I → ℂ),
    M = ∑ i, projector (tens (a i) (b i))

theorem seedC_not_sep : ¬ Sep seedC := by
  rintro ⟨r,a,b,h⟩
  have vanish (k : K) (i : Fin r) : dotProduct (tileC k) (tens (a i) (b i)) = 0 := by
    let z := tileC k
    have h0 : expectation z seedC = 0 := by
      unfold expectation z
      rw [seedC_kills, dotProduct_zero]
    rw [h, expectation_sum] at h0
    simp_rw [expectation_projector] at h0
    have hs := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.zero_re] at hs
    have he (i : Fin r) :
        (star (dotProduct (star (tens (a i) (b i))) z) *
         dotProduct (star (tens (a i) (b i))) z).re =
        Complex.normSq (dotProduct (star (tens (a i) (b i))) z) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp only [Complex.ofReal_re]
    simp_rw [he] at hs
    have hi : Complex.normSq (dotProduct (star (tens (a i) (b i))) z) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hs i (Finset.mem_univ _)
    have hc := Complex.normSq_eq_zero.mp hi
    have hr := congrArg star hc
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, star_zero] at hr
    have hz (j : Basis) : star (z j) = z j := by
      simp [z, tileC, cq]
    simp_rw [hz] at hr
    simpa only [dotProduct, z, mul_comm] using hr
  apply seedC_nonzero
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  rcases tiles_unextendible (a i) (b i) (fun k => vanish k i) with ha | hb
  · ext j k; simp [ha, projector, tens]
  · ext j k; simp [hb, projector, tens]

#print axioms seedC_not_sep
end PPTTiles
