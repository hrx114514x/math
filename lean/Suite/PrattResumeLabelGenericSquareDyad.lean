import Suite.PrattResumeLabelGenericInteriorMarked
import Suite.PrattResumeLabelGenericInteriorBudget
import Suite.PrattResumeLabelGenericBoundaryBoth
import Suite.PrattResumeLabelGenericBoundaryDiagonal
import Suite.PrattResumeLabelGenericDiagonalWindow
import Suite.PrattResumeLabelBoundarySquareAbs
import Suite.PrattResumeLabelOffdiagBoundaryWindowSum
import Suite.PrattResumeLabelCenteredInteriorModel
import Suite.PrattResumeLabelCenteredAbsorb
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_labels_generic_quadratic_child_dyad (H : PrattLabelsExternalH)
    (a B d : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0<B) (hd : 1-a<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ Y : ℕ→ℝ,(∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,(∑ q∈children p,Y q)^2)-
        (X:ℝ)/U*(prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)+
          prattLabelTriangularOffDiag Y (prattLabelInteriorNatCut X))|≤(X:ℝ)*U^d := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_generic_marked_interior H a 1 B hB ha ha' (by norm_num)
  obtain ⟨A,hA,HA⟩:=pratt_label_generic_interior_error_short B hB
  obtain ⟨R,hR,HR⟩:=pratt_label_generic_boundary_diagonal B hB
  obtain ⟨S,hS,HS⟩:=pratt_label_generic_offdiag_boundary_sqrt B hB
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have d₀ : 0<d := by linarith
  have h₁ := hLog.eventually (pratt_label_absorb_real_power (-1) d K (1/4) (by linarith) hK.le (by norm_num))
  have h₂ := hLog.eventually (pratt_label_absorb_real_power_log (1-a) d (K*A) (1/4) hd (by positivity) (by norm_num))
  have h₃ := hLog.eventually (pratt_label_absorb_real_power (1/2) d (R+S) (1/2) (by linarith) (by positivity) (by norm_num))
  filter_upwards [HK,HS,h₁,h₂,h₃,hLog.eventually (eventually_ge_atTop (256:ℝ)),
    eventually_ge_atTop (1:ℕ)] with X HK HS H₁ H₂ H₃ hU hX
  dsimp only
  intro Y hY
  let U := Real.log (X:ℝ)
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let W := prattLabelInteriorSquareWeight X Y
  let M := prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)+
    prattLabelTriangularOffDiag Y (prattLabelInteriorNatCut X)
  let r (p : ℕ) := (∑ q∈children p,Y q)^2
  let i (p : ℕ) := ∑ z∈((children p×ˢchildren p).filter
    (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2
  let b (p : ℕ) := ∑ q∈(children p).filter (fun q=>q∉prattLabelSourceCutoff X),Y q^2
  let L (p : ℕ) := ∑ z∈((children p×ˢchildren p).filter
    (fun z=>z.1<z.2 ∧ z.1*z.2∉prattLabelSourceCutoff X)),2*|Y z.1*Y z.2|
  change 256≤U at hU
  have hU₀ : 0<U := by linarith
  have hNat : 0<X := by omega
  have hS₁ := HK Y hY
  change |(∑ p∈P,i p)-(X:ℝ)/U*(∑ d∈prattLabelSourceCutoff X,W d/(d.totient:ℝ))|≤_ at hS₁
  rw [pratt_label_interior_model_exact X Y] at hS₁
  change |(∑ p∈P,i p)-(X:ℝ)/U*M|≤_ at hS₁
  have hErr := HA X hNat (by linarith : 4≤U) Y hY
  have hS₂ : |(∑ p∈P,i p)-(X:ℝ)/U*M|≤(1/2)*(X:ℝ)*U^d := by
    refine hS₁.trans ?_
    change K*U^(-(1:ℝ))≤1/4*U^d at H₁
    change K*A*U^(1-a)*(1+Real.log U)≤1/4*U^d at H₂
    calc
      _ ≤ K*((X:ℝ)*U^(-(1:ℝ))+(X:ℝ)*U^(-a)*(A*U*(1+Real.log U))) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hErr (by positivity)) _) hK.le
      _ = (X:ℝ)*(K*U^(-(1:ℝ))+K*A*(U^(-a)*U^(1:ℝ))*(1+Real.log U)) := by rw [Real.rpow_one]; ring
      _ = (X:ℝ)*(K*U^(-(1:ℝ))+K*A*U^(1-a)*(1+Real.log U)) := by
        rw [←Real.rpow_add hU₀,show -a+1=1-a by ring]
      _ ≤ (X:ℝ)*(1/4*U^d+1/4*U^d) := mul_le_mul_of_nonneg_left (add_le_add H₁ H₂) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hBdy := HR X hU Y hY
  rw [pratt_label_generic_diagonal_window_sum] at hBdy
  change (∑ p∈P,b p)≤R*(X:ℝ)*Real.sqrt U at hBdy
  have hOff := HS Y hY
  change (∑ z∈prattLabelOffdiagBoundaryTriples X,
    (fun w : ℕ×ℕ=>2*|Y w.1*Y w.2|) z.2)≤_ at hOff
  rw [pratt_label_offdiag_boundary_window_sum X (fun w : ℕ×ℕ=>2*|Y w.1*Y w.2|)] at hOff
  change (∑ p∈P,L p)≤S*(X:ℝ)*Real.sqrt U at hOff
  have hEnv : (∑ p∈P,b p)+(∑ p∈P,L p)≤(1/2)*(X:ℝ)*U^d := by
    change (R+S)*U^(1/2:ℝ)≤(1/2)*U^d at H₃
    calc
      _ ≤ R*(X:ℝ)*Real.sqrt U+S*(X:ℝ)*Real.sqrt U := add_le_add hBdy hOff
      _ = (X:ℝ)*((R+S)*U^(1/2:ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ ≤ (X:ℝ)*((1/2)*U^d) := mul_le_mul_of_nonneg_left H₃ (Nat.cast_nonneg _)
      _ = _ := by ring
  have hAbs : |(∑ p∈P,r p)-(∑ p∈P,i p)-(∑ p∈P,b p)|≤∑ p∈P,L p := by
    rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (fun p _=>pratt_label_prime_child_square_boundary_abs X p Y))
  have he : (∑ p∈P,r p)-(X:ℝ)/U*M=
      ((∑ p∈P,r p)-(∑ p∈P,i p)-(∑ p∈P,b p))+
      ((∑ p∈P,i p)-(X:ℝ)/U*M)+(∑ p∈P,b p) := by ring
  change |(∑ p∈P,r p)-(X:ℝ)/U*M|≤(X:ℝ)*U^d
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) :
    0≤∑ p∈P,b p)]
  have H := abs_add_le ((∑ p∈P,r p)-(∑ p∈P,i p)-(∑ p∈P,b p))
    ((∑ p∈P,i p)-(X:ℝ)/U*M)
  linarith only [H,hAbs,hS₂,hEnv]

#print axioms pratt_labels_generic_quadratic_child_dyad
end
end Pratt
