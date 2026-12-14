import Suite.PrattResumeLabelDepthResidualTruncation
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000

/-- Error accounting on the literal root cohort and finite subprobability
sample rows. Only the average missing mass/residual and the two actual
small-mark estimates are needed. -/
theorem pratt_label_sample_root_truncation {α β γ : Type*} [DecidableEq β]
    (P : Finset α) (Q : α→Finset β) (T : α→Finset γ) (R : α→γ→Finset β)
    (p : α→γ→ℝ) (B : α→ℝ) (w g : β→ℝ)
    (hR : ∀ a∈P,∀ j∈T a,R a j⊆Q a)
    (hp : ∀ a∈P,∀ j∈T a,0≤p a j) (hP : ∀ a∈P,(∑ j∈T a,p a j)≤1)
    (hw : ∀ a∈P,∀ q∈Q a,0≤w q) (hQ : ∀ a∈P,(∑ q∈Q a,w q)≤1)
    (δ : ℝ) (hδ : 0<δ) (F : PrattBoundedSmoothTest)
    (C : ℝ) (hC : ∀ x,|F.f x|≤C) :
    let full (a : α) := 1+∑ q∈Q a,w q*g q
    let part (a : α) (j : γ) := 1+∑ q∈R a j,w q*g q
    let small (a : α) := ∑ q∈(Q a).filter (fun q=>w q≤δ),w q*|g q|
    let res (a : α) (j : γ) := 1-∑ q∈R a j,w q
    |(∑ a∈P,F.f (B a))-(∑ a∈P,∑ j∈T a,p a j*F.f (part a j))|≤
      (2*C+1)*(∑ a∈P,(|B a-full a|+small a))+
        C*(∑ a∈P,(1-∑ j∈T a,p a j))+
        (2*C/δ)*(∑ a∈P,∑ j∈T a,p a j*res a j) := by
  dsimp only
  let full (a : α) := 1+∑ q∈Q a,w q*g q
  let part (a : α) (j : γ) := 1+∑ q∈R a j,w q*g q
  let small (a : α) := ∑ q∈(Q a).filter (fun q=>w q≤δ),w q*|g q|
  let res (a : α) (j : γ) := 1-∑ q∈R a j,w q
  let mass (a : α) := ∑ j∈T a,p a j
  let lo (a : α) := ∑ j∈T a,p a j*F.f (part a j)
  let K := 2*C+1
  have hC₀ : 0≤C := (abs_nonneg _).trans (hC 0)
  have hK : 0≤K := by unfold K; positivity
  have hS (a : α) (ha : a∈P) : 0≤small a :=
    Finset.sum_nonneg (fun q hq=>mul_nonneg (hw a ha q (Finset.mem_filter.mp hq).1) (abs_nonneg _))
  have hSub (a : α) (ha : a∈P) :
      |F.f (full a)-lo a|≤K*small a+C*(1-mass a)+(2*C/δ)*(∑ j∈T a,p a j*res a j) := by
    have he : F.f (full a)-lo a=
        (1-mass a)*F.f (full a)+∑ j∈T a,p a j*(F.f (full a)-F.f (part a j)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,lo,mass]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    have hL : |(1-mass a)*F.f (full a)|≤C*(1-mass a) := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hP a ha))]
      exact (mul_le_mul_of_nonneg_left (hC _) (sub_nonneg.mpr (hP a ha))).trans_eq (mul_comm _ _)
    have hR' : |∑ j∈T a,p a j*(F.f (full a)-F.f (part a j))|≤
        K*small a+ (2*C/δ)*(∑ j∈T a,p a j*res a j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hJ (j : γ) (hj : j∈T a) :
          |p a j*(F.f (full a)-F.f (part a j))|≤
            p a j*(K*small a+(2*C/δ)*res a j) := by
        rw [abs_mul,abs_of_nonneg (hp a ha j hj)]
        apply mul_le_mul_of_nonneg_left _ (hp a ha j hj)
        exact (pratt_label_finite_recursion_residual_truncation (Q a) (R a j) (hR a ha j hj)
          w g (hw a ha) (hQ a ha) δ hδ F C hC).trans_eq (by change _=K*small a+(2*C/δ)*res a j; ring)
      refine (Finset.sum_le_sum hJ).trans ?_
      simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,show ∀ x y : ℝ,x*(2*C/δ*y)=
        (2*C/δ)*(x*y) by intros; ring,←Finset.mul_sum]
      exact add_le_add_right
        ((mul_le_mul_of_nonneg_right (hP a ha) (mul_nonneg hK (hS a ha))).trans_eq (one_mul _)) _
    exact (add_le_add hL hR').trans_eq (by ring)
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun a ha=> (abs_sub_le _ (F.f (full a)) _).trans
    (add_le_add (F.global_lipschitz_bound C hC _ _) (hSub a ha)))).trans_eq ?_
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  ring

#print axioms pratt_label_sample_root_truncation
end
end Pratt
