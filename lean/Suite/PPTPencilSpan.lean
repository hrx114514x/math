import Suite.PPTPencilLipschitz
import Suite.PPTInverseRobust
import Suite.PPTIntegerInverse
import Suite.PPTPencilNative

open scoped BigOperators Matrix

namespace PPTPencilSpan
noncomputable section
open PPTPencilKernel PPTPencilRoots PPTPencilLipschitz PPTIntegerInverse

def atScale (S : Array ℤ) (i : PPTPencilRoots.K) : ℤ := S[i.val]?.getD 0

private theorem interp_entry {n : ℕ} (T : Table) (s : Finset PPTPencilRoots.K)
    (h : s.card = n) (i j : Fin n) :
    get (interp n T s h) i.val j.val = get T (s.orderEmbOfFin h i).val j.val := by
  simp [PPTIntegerInverse.get,interp,Array.getElem?_ofFn,i.isLt]

def rootVector {n : ℕ} (poly : Fin n → IP) (x : PPTPencilRoots.K → ℝ)
    (k : PPTPencilRoots.K) (j : Fin n) : ℂ := (eval (x k) (poly j) : ℝ)

theorem spanfrom {n : ℕ} (T : Table) (S : Array ℤ)
    (poly : Fin n → IP) (x : PPTPencilRoots.K → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ))
    (hcert : checkAll n T)
    (happrox : ∀ i j, certApprox i (poly j) (atScale S i) (get T i.val j.val))
    (a : Fin n → ℂ) (outer : Finset PPTPencilRoots.K) (hlarge : n ≤ outer.card)
    (hz : ∀ k ∈ outer, dotProduct (star (rootVector poly x k)) a = 0) : a = 0 := by
  obtain ⟨sub,hsub,hs⟩ := Finset.exists_subset_card_eq hlarge
  obtain ⟨d,R,_,hrow,hmul⟩ := witnessed n T hcert sub hs
  let label := sub.orderEmbOfFin hs
  let Num : Matrix (Fin n) (Fin n) ℂ := fun i j => (get (interp n T sub hs) i.val j.val : ℤ)
  let Inv : Matrix (Fin n) (Fin n) ℂ := fun i j => (get R i.val j.val : ℤ)
  let M : ℝ := PPTPencilRounded.den
  let scl (i : Fin n) : ℝ := scaleQ (atScale S (label i))
  let Y : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    ((M * eval (x (label i)) (poly j) / scl i : ℝ) : ℂ)
  have hId : Inv * Num = (d:ℂ) • 1 := by
    ext i j
    have hh := congrArg (Int.castRingHom ℂ) (hmul i j)
    simp only [map_sum,map_mul] at hh
    change (∑ k : Fin n, (get R i.val k.val : ℂ) *
      (get (interp n T sub hs) k.val j.val : ℂ)) = (((d:ℂ) • 1 : Matrix _ _ ℂ) i j)
    by_cases h : i=j
    · simpa [Matrix.one_apply,h] using hh
    · simpa [Matrix.one_apply,h] using hh
  have hNorm (i : Fin n) : (n:ℝ)*(∑ j, ‖Inv i j‖) < ‖(d:ℂ)‖ := by
    change (n:ℝ)*(∑ j : Fin n, ‖(get R i.val j.val : ℂ)‖) < ‖(d:ℂ)‖
    simp only [Complex.norm_intCast]
    exact_mod_cast hrow i
  have hNear (i j : Fin n) : ‖Y i j - Num i j‖ ≤ 1 := by
    change ‖((M * eval (x (label i)) (poly j) / scl i : ℝ) : ℂ) -
        (get (interp n T sub hs) i.val j.val : ℂ)‖ ≤ 1
    rw [interp_entry, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact approx_at (label i) (poly j) (atScale S (label i)) (get T (label i).val j.val)
      (happrox (label i) j) (x (label i)) (hx (label i))
  have hYa : Y.mulVec a = 0 := by
    funext i
    have hzi := hz (label i) (hsub (sub.orderEmbOfFin_mem hs i))
    change (∑ j : Fin n, Y i j * a j) = 0
    calc
      _ = (↑(M/scl i) : ℂ) * dotProduct (star (rootVector poly x (label i))) a := by
        rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Y, Pi.star_apply, rootVector, Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      _ = 0 := by rw [hzi,mul_zero]
  exact PPTInverseRobust.injective_of_certificate Y Num Inv (d:ℂ) hId hNorm hNear a hYa

private theorem left_approx : ∀ i j,
    certApprox i (leftPoly j) (atScale PPTPencilRounded.leftScale i)
      (get PPTPencilRounded.left i.val j.val) := by native_decide
private theorem right_approx : ∀ i j,
    certApprox i (rightPoly j) (atScale PPTPencilRounded.rightScale i)
      (get PPTPencilRounded.right i.val j.val) := by native_decide

theorem actual_left_span (x : PPTPencilRoots.K → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ))
    (a : A → ℂ) (s : Finset PPTPencilRoots.K) (hs : 6 ≤ s.card)
    (hz : ∀ k ∈ s, dotProduct (star (rootVector leftPoly x k)) a = 0) : a = 0 :=
  spanfrom _ _ leftPoly x hx PPTPencilNative.left_all left_approx a s hs hz

theorem actual_right_span (x : PPTPencilRoots.K → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ))
    (a : B → ℂ) (s : Finset PPTPencilRoots.K) (hs : 10 ≤ s.card)
    (hz : ∀ k ∈ s, dotProduct (star (rootVector rightPoly x k)) a = 0) : a = 0 :=
  spanfrom _ _ rightPoly x hx PPTPencilNative.right_all right_approx a s hs hz

#print axioms actual_left_span
#print axioms actual_right_span

end
end PPTPencilSpan
