import Suite.PPTActivationWinningObservable
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame PPTActivationEffects
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4500000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
local notation "C" => Matrix (A×B) (A×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

def localBornWeights (U : X→L→Matrix A A ℂ) (a : A→ℂ) (x : X) (j : L) : ℝ := (form (U x j) a a).re

theorem local_weights_nonnegative (U : X→L→Matrix A A ℂ) (p : ∀ x,POVM (U x)) (a : A→ℂ) :
    ∀ x j,0≤localBornWeights U a x j := fun x j=>Complex.nonneg_iff.mp ((p x).1 j |>.2 a) |>.1

theorem local_weights_sum (U : X→L→Matrix A A ℂ) (p : ∀ x,POVM (U x)) (a : A→ℂ) (unit : quadSize a=1) :
    ∀ x,∑ j,localBornWeights U a x j=1 := by
  intro x
  rw [show (∑ j,localBornWeights U a x j)=(∑ j,form (U x j) a a).re by simp [localBornWeights,Complex.re_sum]]
  rw [←slotForm_sum,(p x).2,form_one_real,unit,Complex.ofReal_one,Complex.one_re]

theorem product_vector_born_weights (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (a : A→ℂ) (b : B→ℂ) (uu : ∀ x,POVM (U x)) (vv : ∀ y,POVM (V y))
    (x : X) (y : Y) (i : L) (j : M) :
    (weight (pairOuter (prodVec a b) (prodVec a b)) (U x i) (V y j)).re =
      localBornWeights U a x i*localBornWeights V b y j := by
  rw [weight,trace_product_rankOne,kronecker_product_form]
  have y0 : 0≤form (V y j) b b := (vv y).1 j |>.2 b
  rw [Complex.mul_re,(Complex.nonneg_iff.mp y0).2.symm,mul_zero,sub_zero]
  rfl

def deterministicGameScore (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (f : X→L) (g : Y→M) : ℝ :=
  ∑ x,∑ y,q x y*winningCoefficient win x y (f x) (g y)

theorem stochastic_product_score_le_classical
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (s : ℝ)
    (p : X→L→ℝ) (r : Y→M→ℝ) (p0 : ∀ x a,0≤p x a) (r0 : ∀ y b,0≤r y b)
    (pm : ∀ x,∑ a,p x a=1) (rm : ∀ y,∑ b,r y b=1)
    (cap : ∀ f g,deterministicGameScore win q f g≤s) :
    (∑ x,∑ y,∑ a,∑ b,q x y*winningCoefficient win x y a b*(p x a*r y b))≤s := by
  have eq (x : X) (y : Y) :
      (∑ a,∑ b,q x y*winningCoefficient win x y a b*(p x a*r y b)) =
      ∑ f,∑ g,tableLaw p f*tableLaw r g*(q x y*winningCoefficient win x y (f x) (g y)) := by
    rw [paired_product_table_expectation p r pm rm x y (fun a b=>q x y*winningCoefficient win x y a b)]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [eq]
  have order : (∑ x,∑ y,∑ f,∑ g,tableLaw p f*tableLaw r g*
        (q x y*winningCoefficient win x y (f x) (g y))) =
      ∑ f,∑ g,tableLaw p f*tableLaw r g*deterministicGameScore win q f g := by
    conv_lhs =>
      enter [2,x,2,y]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,x]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,x,2,g]
      rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,g]
      rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    simp only [deterministicGameScore,Finset.mul_sum]
  rw [order]
  have P (f : X→L) : 0≤tableLaw p f := Finset.prod_nonneg (fun x _=>p0 x (f x))
  have R (g : Y→M) : 0≤tableLaw r g := Finset.prod_nonneg (fun y _=>r0 y (g y))
  calc
    _≤∑ f,∑ g,tableLaw p f*tableLaw r g*s :=
      Finset.sum_le_sum (fun f _=>Finset.sum_le_sum (fun g _=>mul_le_mul_of_nonneg_left (cap f g) (mul_nonneg (P f) (R g))))
    _ = ∑ f,tableLaw p f*(∑ g,tableLaw r g)*s := by
      simp only [Finset.mul_sum,Finset.sum_mul]
    _ = s := by
      rw [tableLaw_sum r rm]
      simp only [mul_one]
      rw [←Finset.sum_mul,tableLaw_sum p pm,one_mul]

theorem winning_product_score_le_classical
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (s : ℝ)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (cap : ∀ f g,deterministicGameScore win q f g≤s)
    (a : A→ℂ) (b : B→ℂ) (au : quadSize a=1) (bu : quadSize b=1) :
    (winningObservable win q U V*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s := by
  simp only [winning_observable_trace,product_vector_born_weights U V a b u v]
  exact stochastic_product_score_le_classical win q s _ _ (local_weights_nonnegative U u a)
    (local_weights_nonnegative V v b) (local_weights_sum U u a au) (local_weights_sum V v b bu) cap

theorem transpose_winning_product_score_le_classical
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (s : ℝ)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (cap : ∀ f g,deterministicGameScore win q f g≤s)
    (a : A→ℂ) (b : B→ℂ) (au : quadSize a=1) (bu : quadSize b=1) :
    (ptWord (winningObservable win q U V)*pairOuter (prodVec a b) (prodVec a b)).trace.re≤s := by
  rw [winning_observable_PT]
  exact winning_product_score_le_classical win q s U _ u (fun y=>transpose_povm _ (v y)) cap a b au bu

#print axioms winning_product_score_le_classical
#print axioms transpose_winning_product_score_le_classical
end
end PPTActivationSchmidt
