import Suite.FranklV22ThreeCopyKLGroup
import Suite.FranklV10ShiftCrossEntropy
import Suite.FranklV10MaskedCoarsen

namespace FranklV22ThreeCopyTensorKL
open Real Finset FranklV22ThreeCopyKLGroup FranklV10ShiftCrossEntropy FranklV10Coupling
noncomputable section
variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]

def marginal (P : (J→A)→ℝ) (j : J) (a : A) : ℝ :=
  ∑ x∈univ.filter (fun x : J→A => x j=a),P x

theorem marginal_exp (P : (J→A)→ℝ) (j : J) (f : A→ℝ) :
    (∑ a,marginal P j a*f a) = ∑ x,P x*f (x j) := by
  simp only [marginal,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

theorem marginal_total (P : (J→A)→ℝ) (j : J) : ∑ a,marginal P j a=∑ x,P x := by
  simpa only [mul_one] using marginal_exp P j (fun _ => 1)

theorem marginal_nn (P : (J→A)→ℝ) (hp : ∀ x,0≤P x) (j : J) (a : A) :
    0≤marginal P j a := sum_nonneg (fun x _ => hp x)

theorem product_cross (P : (J→A)→ℝ) (Q : J→A→ℝ) (hp : ∀ x,0≤P x)
    (hpos : ∀ x,0<P x → ∀ j,0<Q j (x j)) :
    (∑ x,-(P x*log (∏ j,Q j (x j)))) =
      ∑ j,∑ a,-(marginal P j a*log (Q j a)) := by
  have hh (x : J→A) : -(P x*log (∏ j,Q j (x j))) =
      ∑ j,-(P x*log (Q j (x j))) := by
    rcases eq_or_lt_of_le (hp x) with he|he
    · simp [←he]
    · rw [log_prod _ _ (fun j _ => (hpos x he j).ne'),mul_sum,sum_neg_distrib]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have he := marginal_exp P j (fun a => -log (Q j a))
  simpa only [mul_neg] using he.symm

theorem tensor_entropy_subadditive (P : (J→A)→ℝ) (hp : ∀ x,0≤P x) (hm : ∑ x,P x=1) :
    (∑ x,entropyTerm (P x))≤∑ j,∑ a,entropyTerm (marginal P j a) := by
  let Q := marginal P
  have hQt : (∑ x : J→A,∏ j,Q j (x j))=1 := by
    rw [←Fintype.prod_sum]
    simp [Q,marginal_total,hm]
  have hpos (x : J→A) (hx : 0<P x) (j : J) : 0<Q j (x j) := by
    have hh : P x≤Q j (x j) :=
      single_le_sum (s:=univ.filter (fun y : J→A => y j=x j)) (fun y _ => hp y) (by simp)
    exact hx.trans_le hh
  have hh := finite_cross_entropy_dominates (univ : Finset (J→A)) P
      (fun x => ∏ j,Q j (x j)) (fun x _ => hp x)
      (fun x _ => prod_nonneg (fun j _ => marginal_nn P hp j (x j))) hm hQt
      (fun x _ hx => prod_pos (fun j _ => hpos x hx j))
  rw [product_cross P Q hp hpos] at hh
  exact hh

/-- KL tensor inequality from finite entropy subadditivity and the
actual factorized product reference. -/
theorem tensor_kl_rows (P : (J→A)→ℝ) (q : A→ℝ)
    (hp : ∀ x,0≤P x) (hm : ∑ x,P x=1) (hq : ∀ a,0<q a) :
    (∑ j,∑ a,term (marginal P j a) (q a)) ≤
      ∑ x,term (P x) (∏ j,q (x j)) := by
  have he (j : J) (a : A) : term (marginal P j a) (q a) =
      -(marginal P j a*log (q a))-entropyTerm (marginal P j a) := by
    rw [term_log (marginal_nn P hp j a) (hq a)]
    unfold entropyTerm
    ring
  have h' (x : J→A) : term (P x) (∏ j,q (x j)) = -(P x*log (∏ j,q (x j)))-entropyTerm (P x) := by
    rw [term_log (hp x) (prod_pos (fun j _ => hq (x j)))]
    unfold entropyTerm
    ring
  simp_rw [he,h',sum_sub_distrib]
  rw [product_cross P (fun _ => q) hp (fun x _ j => hq (x j))]
  exact sub_le_sub_left (tensor_entropy_subadditive P hp hm) _

end
end FranklV22ThreeCopyTensorKL
#print axioms FranklV22ThreeCopyTensorKL.tensor_kl_rows
