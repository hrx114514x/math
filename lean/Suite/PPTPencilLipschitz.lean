import Suite.PPTPencilRoots
import Suite.PPTPencilRounded

namespace PPTPencilLipschitz
open PPTPencilKernel PPTPencilRoots
noncomputable section

def magnitude : IP → ℤ
  | [] => 0
  | a::p => |a| + 50*magnitude p

def lip : IP → ℤ
  | [] => 0
  | _::p => 50*lip p + magnitude p

theorem mag_nonneg (p : IP) : 0 ≤ magnitude p := by
  induction p with
  | nil => simp [magnitude]
  | cons a p ih => simpa [magnitude] using add_nonneg (abs_nonneg a) (mul_nonneg (by decide : (0:ℤ) ≤ 50) ih)

theorem lip_nonneg (p : IP) : 0 ≤ lip p := by
  induction p with
  | nil => simp [lip]
  | cons a p ih => simpa [lip] using add_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 50) ih) (mag_nonneg p)

theorem eval_magnitude (p : IP) (x : ℝ) (hx : |x| ≤ 50) :
    |eval x p| ≤ (magnitude p : ℝ) := by
  induction p with
  | nil => simp [magnitude,eval]
  | cons a p ih =>
    simp only [eval,magnitude,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_abs]
    calc
      _ ≤ |(a:ℝ)|+|x*eval x p| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        gcongr

theorem eval_lip (p : IP) (x q : ℝ) (hx : |x| ≤ 50) (hq : |q| ≤ 50) :
    |eval x p-eval q p| ≤ (lip p : ℝ)*|x-q| := by
  induction p with
  | nil => simp [lip,eval]
  | cons a p ih =>
    have h : eval x (a::p)-eval q (a::p) =
        x*(eval x p-eval q p) + (x-q)*eval q p := by
      simp only [eval]; ring
    rw [h]
    calc
      _ ≤ |x*(eval x p-eval q p)|+|(x-q)*eval q p| := abs_add_le _ _
      _ ≤ 50*((lip p : ℝ)*|x-q|)+|x-q| * (magnitude p : ℝ) := by
        simp only [abs_mul]
        gcongr
        exact eval_magnitude p q hq
      _ = _ := by simp only [lip,Int.cast_add,Int.cast_mul,Int.cast_ofNat]; ring

open PPTPencilIntervals
def midpoint (i : K) : ℚ := (loQ i+hiQ i)/2

private theorem small_bracket :
    ∀ i, |loQ i| ≤ 50 ∧ |hiQ i| ≤ 50 ∧ hiQ i-loQ i ≤ 1/(denom:ℚ) := by
  native_decide

private theorem root_error (i : K) (x : ℝ) (hx : x ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ)) :
    |x| ≤ 50 ∧ |(midpoint i : ℝ)| ≤ 50 ∧ |x-(midpoint i : ℝ)| ≤ 1/(denom:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := small_bracket i
  have h1' : |(loQ i : ℝ)| ≤ 50 := by exact_mod_cast h1
  have h2' : |(hiQ i : ℝ)| ≤ 50 := by exact_mod_cast h2
  have h3' : (hiQ i : ℝ)-(loQ i : ℝ) ≤ 1/(denom:ℝ) := by
    have hq : ((↑(hiQ i-loQ i : ℚ)):ℝ) ≤ (↑((1:ℚ)/(denom:ℚ)):ℝ) :=
      Rat.cast_le.mpr h3
    push_cast at hq
    exact hq
  have hmid : (midpoint i : ℝ) = ((loQ i : ℝ)+(hiQ i : ℝ))/2 := by
    unfold midpoint
    push_cast
    rfl
  have hL := (abs_le.mp h1').1
  have hR := (abs_le.mp h2').2
  have hx1 := hx.1
  have hx2 := hx.2
  rw [hmid]
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def scaleQ (S : ℤ) : ℚ := (S : ℚ) / (denom : ℚ)

def certApprox (i : K) (p : IP) (S N : ℤ) : Prop :=
  0 < S ∧
  |(PPTPencilRounded.den:ℚ)*eval (midpoint i) p/(scaleQ S)-(N:ℚ)| +
    (PPTPencilRounded.den:ℚ)*(lip p:ℚ)/(S:ℚ) ≤ 1

instance (i : K) (p : IP) (S N : ℤ) : Decidable (certApprox i p S N) := by
  unfold certApprox
  infer_instance

/-- Exact, checked midpoint approximations extend to the whole certified
root bracket, without deciding any propositions about an algebraic real. -/
theorem approx_at (i : K) (p : IP) (S N : ℤ) (h : certApprox i p S N)
    (x : ℝ) (hx : x ∈ Set.Icc (loQ i : ℝ) (hiQ i : ℝ)) :
    |(PPTPencilRounded.den:ℝ)*eval x p/(scaleQ S:ℝ)-(N:ℝ)| ≤ 1 := by
  obtain ⟨hx0,hq0,hdist⟩ := root_error i x hx
  have hS : 0 < (S:ℝ) := by exact_mod_cast h.1
  have hdenom : 0 < (denom:ℝ) := by exact_mod_cast (show 0 < denom by decide)
  let M : ℝ := PPTPencilRounded.den
  let s : ℝ := scaleQ S
  have hs : s = (S:ℝ)/(denom:ℝ) := by dsimp [s,scaleQ]; push_cast <;> rfl
  have hs0 : 0 < s := hs ▸ div_pos hS hdenom
  have hM : 0 ≤ M := Nat.cast_nonneg _
  let q : ℝ := midpoint i
  have heval : eval q p = (↑(eval (midpoint i) p : ℚ) : ℝ) :=
    (eval_map (Rat.castHom ℝ) (midpoint i) p).symm
  have hh : |M*eval q p/s-(N:ℝ)|+M*(lip p:ℝ)/(S:ℝ) ≤ 1 := by
    rw [heval]
    change |(PPTPencilRounded.den:ℝ)*(↑(eval (midpoint i) p : ℚ) : ℝ)/(scaleQ S:ℝ)-(N:ℝ)| +
      (PPTPencilRounded.den:ℝ)*(lip p:ℝ)/(S:ℝ) ≤ 1
    exact_mod_cast h.2
  have hdiff : |eval x p-eval q p| ≤ (lip p:ℝ)*(1/(denom:ℝ)) :=
    (eval_lip p x q hx0 hq0).trans (mul_le_mul_of_nonneg_left hdist
      (by exact_mod_cast lip_nonneg p))
  have he : M*eval x p/s-(N:ℝ) =
      (M/s)*(eval x p-eval q p)+(M*eval q p/s-(N:ℝ)) := by ring
  change |M*eval x p/s-(N:ℝ)| ≤ 1
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg hM hs0.le)]
  calc
    _ ≤ (M/s)*((lip p:ℝ)*(1/(denom:ℝ)))+|M*eval q p/s-(N:ℝ)| :=
      add_le_add_right (mul_le_mul_of_nonneg_left hdiff (div_nonneg hM hs0.le)) _
    _ = M*(lip p:ℝ)/(S:ℝ)+|M*eval q p/s-(N:ℝ)| := by
      rw [hs]
      field_simp [hS.ne',hdenom.ne'] <;> ring
    _ ≤ 1 := by linarith only [hh]

#print axioms approx_at

end
end PPTPencilLipschitz
