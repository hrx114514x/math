import Suite.PrattResumeLabelCenteredInteriorMarked
import Suite.PrattResumeLabelSquareFiber
import Suite.PrattResumeLabelMarkedLawSource
import Suite.PrattResumeLabelCenteredBaseMoment

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact marked interior transfer for actual p and all actual ordered pairs of
children, with support and uniform W bounds derived rather than assumed. -/
theorem pratt_labels_generic_marked_interior (H : PrattLabelsExternalH) (a A C : ℝ) (hC : 0<C)
    (ha : 0<a) (ha' : a<1/2) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ Y : ℕ→ℝ, (∀ q,q.Prime→|Y q|≤C*Real.log (q:ℝ))→
      let W := prattLabelInteriorSquareWeight X Y
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ z∈((children p×ˢchildren p).filter
           (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2)-
        ((X:ℝ)/U)*(∑ d∈prattLabelSourceCutoff X,W d/(d.totient:ℝ))|≤
        K*((X:ℝ)*U^(-A)+(X:ℝ)*U^(-a)*
          (∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_marked_divisors_source H a A ha ha' hA
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [HK,hLog.eventually (eventually_ge_atTop (max 1 (8*C^2))),
    eventually_ge_atTop (1:ℕ)] with X HX hU hX
  dsimp only
  intro Y hYlog
  let W := prattLabelInteriorSquareWeight X Y
  let U := Real.log (X:ℝ)
  change max 1 (8*C^2)≤U at hU
  have hU₀ : 0≤U := le_trans (by positivity : (0:ℝ)≤1) ((le_max_left _ _).trans hU)
  let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
  have hP : ∀ q∈P,q.Prime := fun _ h=>(Finset.mem_filter.mp h).2
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hL : Real.log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hY (q : ℕ) (hq : q∈P) : |Y q|≤2*C*U := by
    have hqp := hP q hq
    have hqU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have h := Real.log_le_log (by exact_mod_cast hqp.pos) (by exact_mod_cast hqU : (q:ℝ)≤2*(X:ℝ))
    rw [Real.log_mul (by norm_num) hX₀.ne'] at h
    have hh : Real.log (q:ℝ)≤2*U := by
      have := (le_max_left (1:ℝ) (8*C^2)).trans hU
      change Real.log (q:ℝ)≤Real.log (2:ℝ)+U at h
      linarith
    exact (hYlog q hqp).trans
      ((mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring))
  have hW (d : ℕ) : |W d|≤U^3 := by
    change |prattLabelInteriorSquareWeight X Y d|≤_
    unfold prattLabelInteriorSquareWeight
    split_ifs
    · refine (pratt_label_square_weight_uniform P hP Y (2*C*U) (by positivity) hY d).trans ?_
      have hh := mul_le_mul_of_nonneg_right ((le_max_right (1:ℝ) (8*C^2)).trans hU) (sq_nonneg U)
      nlinarith only [hh]
    · simpa using (pow_nonneg hU₀ 3)
  have R := HX W hW (pratt_label_interior_square_weight_support X Y)
  convert R using 3
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp,hpp⟩:=Finset.mem_filter.mp hp
  exact (pratt_label_interior_square_weight_exact X p hpp (Finset.mem_Icc.mp hp).2 Y).symm

#print axioms pratt_labels_generic_marked_interior
end
end Pratt
