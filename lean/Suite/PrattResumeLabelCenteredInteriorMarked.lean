import Suite.PrattResumeLabelSquareFiber
import Suite.PrattResumeLabelMarkedLawSource
import Suite.PrattResumeLabelCenteredBaseMoment

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelInteriorSquareWeight (X : ℕ) (Y : ℕ→ℝ) (d : ℕ) : ℝ :=
  if d∈prattLabelSourceCutoff X then
    prattLabelSquareWeight ((Finset.Icc 1 (2*X)).filter Nat.Prime) Y d
  else 0

theorem pratt_label_interior_square_weight_support (X : ℕ) (Y : ℕ→ℝ) (d : ℕ)
    (h : prattLabelInteriorSquareWeight X Y d≠0) :
    d∈prattLabelSourceCutoff X ∧ prattLabelSourceShape d := by
  by_cases hD : d∈prattLabelSourceCutoff X
  · refine ⟨hD,?_⟩
    let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
    let S := (P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2=d)
    have H : S.Nonempty := by
      by_contra hS
      apply h
      unfold prattLabelInteriorSquareWeight
      rw [if_pos hD]
      change (∑ z∈S,Y z.1*Y z.2)=0
      rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    obtain ⟨z,hz⟩:=H
    obtain ⟨hz,hd⟩:=Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hz
    have hp := (Finset.mem_filter.mp ha).2
    have hq := (Finset.mem_filter.mp hb).2
    by_cases E : z.1=z.2
    · exact Or.inl (by rw [←hd,prattLabelPairDivisor,if_pos E]; exact hp)
    · exact Or.inr ⟨z.1,z.2,hp,hq,E,by simpa [prattLabelPairDivisor,E] using hd.symm⟩
  · exact (h (if_neg hD)).elim

theorem pratt_label_interior_square_weight_exact (X p : ℕ) (hp : p.Prime) (hpU : p≤2*X)
    (Y : ℕ→ℝ) :
    (∑ d∈(p-1).divisors,prattLabelInteriorSquareWeight X Y d)=
       ∑ z∈((children p×ˢchildren p).filter
           (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2 := by
  let D := ⌊(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ)))⌋₊
  let P := (Finset.Icc 1 (2*X)).filter Nat.Prime
  have hP : ∀ q∈P,q.Prime := fun _ h=>(Finset.mem_filter.mp h).2
  have hSup : children p⊆P := by
    intro q hq
    have hqP := child_prime hq
    have hN : 0<p-1 := by have H:=hp.two_le; omega
    have hDvd : q∣p-1 := Nat.dvd_of_mem_primeFactors hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqP.one_lt.le,(Nat.le_of_dvd hN hDvd).trans (by omega)⟩,hqP⟩
  have hPos (d : ℕ) (hd : d∈(p-1).divisors) : 1≤d := Nat.pos_of_dvd_of_pos
    (Nat.mem_divisors.mp hd).1 (by have H:=hp.two_le; omega)
  have hEq : ((p-1).divisors.filter (fun d=>d∈prattLabelSourceCutoff X)) =
      ((p-1).divisors.filter (fun d=>d≤D)) := by
    ext d
    simp only [Finset.mem_filter,prattLabelSourceCutoff,Finset.mem_Icc]
    exact ⟨fun H=>⟨H.1,H.2.2⟩,fun H=>⟨H.1,hPos d H.1,H.2⟩⟩
  unfold prattLabelInteriorSquareWeight
  rw [←Finset.sum_filter,hEq,pratt_label_square_divisor_test p D hp Y P hP hSup]
  congr 1
  ext z
  simp only [Finset.mem_filter,Finset.mem_product,prattLabelSourceCutoff,Finset.mem_Icc]
  refine ⟨fun H=>⟨H.1,?_,H.2⟩,fun H=>⟨H.1,H.2.2⟩⟩
  have Hq := child_prime H.1.1
  have Hr := child_prime H.1.2
  unfold prattLabelPairDivisor
  split_ifs
  · exact Hq.one_lt.le
  · exact Nat.mul_pos Hq.pos Hr.pos

/-- Exact marked interior transfer for actual p and all actual ordered pairs of
children, with support and uniform W bounds derived rather than assumed. -/
theorem pratt_labels_centered_marked_interior (H : PrattLabelsExternalH) (a A : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
      let Y := prattLabelCentered g c
      let W := prattLabelInteriorSquareWeight X Y
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ z∈((children p×ˢchildren p).filter
           (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2)-
        ((X:ℝ)/U)*(∑ d∈prattLabelSourceCutoff X,W d/(d.totient:ℝ))|≤
        K*((X:ℝ)*U^(-A)+(X:ℝ)*U^(-a)*
          (∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_marked_divisors_source H a A ha ha' hA
  let C := 2/Real.log 2+8
  have hC : 0<C := by unfold C; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [HK,hLog.eventually (eventually_ge_atTop (max 1 (8*C^2))),
    eventually_ge_atTop (1:ℕ)] with X HX hU hX
  dsimp only
  intro g c hg hc
  let Y := prattLabelCentered g c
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
    exact (pratt_label_centered_actual_pointwise g c hg hc q hqp).trans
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

#print axioms pratt_label_interior_square_weight_exact
#print axioms pratt_labels_centered_marked_interior
end
end Pratt
