import Suite.FranklV10ShiftTwoAtom

namespace FranklV22ShiftMomentConcavity
open Finset Filter
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J]

def blend (a b : ℝ) (p q : J→ℝ) : J→ℝ := fun i => a*p i+b*q i

def moment (x p : J→ℝ) (n : ℕ) : ℝ := ∑ i,p i*x i^n

def linearWeighted (w p : J→ℝ) : ℝ := ∑ i,p i*w i

def negSquares (coeff : ℕ→ℝ) (x p : J→ℝ) (N : ℕ) :=
  ∑ n∈range N,coeff n*moment x p n^2

theorem moment_blend (x p q : J→ℝ) (a b : ℝ) (n : ℕ) :
    moment x (blend a b p q) n=a*moment x p n+b*moment x q n := by
  unfold moment blend
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem linearWeighted_blend (w p q : J→ℝ) (a b : ℝ) :
    linearWeighted w (blend a b p q)=a*linearWeighted w p+b*linearWeighted w q := by
  unfold linearWeighted blend
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem moment_square_convex {a b u v : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    (a*u+b*v)^2≤a*u^2+b*v^2 := by
  have he : a*u^2+b*v^2-(a*u+b*v)^2=a*b*(u-v)^2 := by
    linear_combination -(a*u^2+b*v^2)*hab
  linarith only [he,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))]

theorem moment_truncation_concave (coef : ℕ→ℝ) (x w p q : J→ℝ) (N : ℕ)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (hc : ∀ n,0≤coef n) :
    let E := fun p => linearWeighted w p-negSquares coef x p N
    a*E p+b*E q≤E (blend a b p q) := by
  dsimp only
  rw [linearWeighted_blend]
  have hh : negSquares coef x (blend a b p q) N≤a*negSquares coef x p N+b*negSquares coef x q N := by
    unfold negSquares
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [moment_blend]
    calc
      _ ≤ coef n*(a*(moment x p n)^2+b*(moment x q n)^2) :=
        mul_le_mul_of_nonneg_left (moment_square_convex ha hb hab) (hc n)
      _ = _ := by ring
  linarith only [hh]

/-- A convergent negative-square expansion of a fixed-mean functional is
concave. This is the limiting step in the common-cell minorant argument,
independent of any numerical optimization. -/
theorem moment_expansion_concave (coef : ℕ→ℝ) (x w p q : J→ℝ)
    (out : (J→ℝ)→ℝ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hc : ∀ n,0≤coef n)
    (hP : Tendsto (fun N => linearWeighted w p-negSquares coef x p N) atTop (𝓝 (out p)))
    (hQ : Tendsto (fun N => linearWeighted w q-negSquares coef x q N) atTop (𝓝 (out q)))
    (hR : Tendsto (fun N => linearWeighted w (blend a b p q)-negSquares coef x (blend a b p q) N)
      atTop (𝓝 (out (blend a b p q)))) :
    a*out p+b*out q≤out (blend a b p q) := by
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul hP).add (tendsto_const_nhds.mul hQ)) hR
  exact Filter.Eventually.of_forall (fun N => moment_truncation_concave coef x w p q N ha hb hab hc)

end
end FranklV22ShiftMomentConcavity
#print axioms FranklV22ShiftMomentConcavity.moment_expansion_concave
