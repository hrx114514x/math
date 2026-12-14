import Suite.FranklV10ShiftAssembly
namespace FranklV22ThreeCopyFlagArithmetic
noncomputable section

def b : ℝ := 257363/27800 + (32/10000)*(1+1/10)
def d : ℝ := 2.12392 + (32/10000)*(2*0.6112-1)
def g : ℝ := 0.00000283
def D : ℝ := b+d+1
def w : ℝ := 0.03
def q : ℝ := w/4+(1-w)/8

/-- Exact algebra passing from the flag-conditioned asymptotic upper bounds
to equation (3). Inputs here are the already-limited entropy inequalities. -/
theorem weightedFlag {a H I C₂ C₃ : ℝ} (ha : 0<a)
    (h : D*(1+g)*a*H ≤
      b*(a^2*I+2*a*(1-a)*H) + d*a*C₂ +
      w*(a^2*C₂+2*a*(1-a)*(1-1/4)*H) +
      (1-w)*(a^2*C₃+2*a*(1-a)*(1-1/8)*H)) :
    (D*g-(b+1-2*q)*(1-a))*H ≤
    a*b*(I-H)+d*(C₂-H)+a*(w*(C₂-H)+(1-w)*(C₃-H)) := by
  apply le_of_mul_le_mul_left _ ha
  unfold D q at *
  nlinarith only [h]

/-- Bounding all achievable entropies by one value yields equation (4). -/
theorem maximum_from_weighted {a H I C₂ C₃ M : ℝ} (ha : 0<a)
    (hI : I≤M) (h₂ : C₂≤M) (h₃ : C₃≤M)
    (h : (D*g-(b+1-2*q)*(1-a))*H ≤
      a*b*(I-H)+d*(C₂-H)+a*(w*(C₂-H)+(1-w)*(C₃-H))) :
    (1+(D*g-(b+1-2*q)*(1-a))/(a*(b+1)+d))*H ≤ M := by
  have hb : 0<b := by norm_num [b]
  have hd : 0<d := by norm_num [d]
  have hw : 0≤w := by norm_num [w]
  have hw' : 0≤1-w := by norm_num [w]
  have hs : 0<a*(b+1)+d := by positivity
  have hbound := le_trans h (add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hI H) (mul_nonneg ha.le hb.le))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ H) hd.le))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ H) hw)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h₃ H) hw')) ha.le))
  apply le_of_mul_le_mul_right _ hs
  rw [show (1+(D*g-(b+1-2*q)*(1-a))/(a*(b+1)+d))*H*(a*(b+1)+d)
      = H*(a*(b+1)+d)+(D*g-(b+1-2*q)*(1-a))*H by
        field_simp [ne_of_gt hs] <;> ring]
  nlinarith only [hbound]

/-- The exact proposed threshold and the strict finite-size arithmetic margin. -/
theorem threshold :
    (0.3888:ℝ)/(1-D*g/(b+1-2*q)) = 168947181270000000/434533408685163637 := by
  norm_num [D,g,b,d,q,w]

theorem finiteSize_margin :
    (168947181270000000/434533408685163637:ℝ)*b/(b+1-2*q)*
       (2*(0.3888*(1-0.3888))^2+2*(0.58)^2*((21/29)*(8/29))^2) > 1/20 := by
  norm_num [b,q,w]
end
end FranklV22ThreeCopyFlagArithmetic
#print axioms FranklV22ThreeCopyFlagArithmetic.weightedFlag
#print axioms FranklV22ThreeCopyFlagArithmetic.threshold
#print axioms FranklV22ThreeCopyFlagArithmetic.finiteSize_margin
#print axioms FranklV22ThreeCopyFlagArithmetic.maximum_from_weighted
