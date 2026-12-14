import Suite.MatroidV10RigidityLoads
import Suite.MatroidV10RyserExtreme
import Suite.MatroidBounds

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Part III's near-extremal gap exclusion on genuine finite support.
    A strictly positive extreme point with total weight below d stays
    at least 1/(2d−1) below it. -/
theorem rigidity_positive_extreme_gap (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (hEdge : ∀ e, (edge e).card=d+1)
    (hColor : ∀ e c, ∃! v, v ∈ edge e ∧ col v=c)
    (hInt : ∀ e g, ∃ v, v∈edge e ∧ v∈edge g)
    (x : E → ℝ)
    (hx : RankFeasible (FKS.vertexRow edge) (fun _ => 1) x)
    (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible (FKS.vertexRow edge) (fun _ => 1) y →
      RankFeasible (FKS.vertexRow edge) (fun _ => 1) z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (hW : (∑ e : E,x e) < (d:ℝ)) :
    1/(2*(d:ℝ)-1) ≤ (d:ℝ) - ∑ e : E,x e := by
  classical
  let W := ∑ e : E,x e
  let η := (d:ℝ)-W
  let k := (d:ℝ)+1
  let row := FKS.vertexRow edge
  let U := Finset.univ.filter (fun v : V => rankLoad x (row v)=1)
  let H : Type := {v : V // rankLoad x (row v)=1}
  let N := (Fintype.card E : ℝ)
  have hη : 0 < η := sub_pos.mpr hW
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < k := by dsimp [k]; linarith
  change 1/(2*(d:ℝ)-1) ≤ η
  apply le_of_not_gt
  intro hSmall
  have hCa (e : E) : (d:ℝ)*x e ≤ 1+η := by
    have hh := intersecting_weight_cap edge x hx.1 hx.2 hInt e
    simp only [hEdge,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh
    change W+(d:ℝ)*x e ≤ _ at hh
    dsimp [η]
    linarith only [hh]
  have hηSmall : η < 1/((d:ℝ)-1) :=
    hSmall.trans_le (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hdeg (v : V) (hv : v∈U) : d ≤ (row v).card :=
    tight_degrees_under_coordinate_cap edge x d η hd hη.le hηSmall hCa v (Finset.mem_filter.mp hv).2
  have hC : U.card = Fintype.card H := by simp [H,U,Fintype.card_subtype]
  have hInj : Function.Injective (traceLinear (fun v : H => row v.val)) :=
    active_trace_injective row (fun _ => 1) x hx hpos hext
  have hCard0 : Fintype.card E ≤ Fintype.card H := by
    simpa using LinearMap.finrank_le_finrank_of_injective hInj
  have hCard : N ≤ (U.card : ℝ) := by
    rw [hC]
    dsimp [N]
    exact_mod_cast hCard0
  have hUColor (c : C) : (U.filter (fun v => col v=c)).card ≤ d-1 := by
    let T := U.filter (fun v => col v=c)
    let A := Finset.univ.filter (fun v : V => col v=c)
    have hSub : T ⊆ A := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
    have hSum : (∑ v ∈ T,rankLoad x (row v)) = T.card := by
      trans ∑ _v ∈ T,(1:ℝ)
      · exact Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
      · simp
    have hLe : (∑ v ∈ T,rankLoad x (row v)) ≤ W := by
      have hh := rigidity_row_loads_per_color edge col hColor x c
      change (∑ v ∈ A,rankLoad x (row v)) = W at hh
      rw [← hh]
      exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun v _ _ => Finset.sum_nonneg (fun e _ => hx.1 e))
    rw [hSum] at hLe
    have hh : (T.card : ℝ) < (d:ℝ) := hLe.trans_lt hW
    have hNat : T.card < d := by exact_mod_cast hh
    change T.card ≤ d-1
    omega
  have hUBound : (U.card : ℝ) ≤ k*((d:ℝ)-1) := by
    have hMass : (∑ c : C, (U.filter (fun v => col v=c)).card) = U.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter U (Finset.univ : Finset C) col
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hUColor c)
    rw [hMass,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hColors] at hh
    have hCast : ((U.card : ℕ):ℝ) ≤ ((d+1 : ℕ):ℝ)*((d-1:ℕ):ℝ) := by exact_mod_cast hh
    rw [Nat.cast_sub (show 1≤d by omega)] at hCast
    simpa [k] using hCast
  have hDegAll : (∑ v : V, ((row v).card : ℝ)) = k*N := by
    have hh := sum_edge_degrees edge
    simp only [hEdge,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hh' : (∑ v : V, (row v).card) = (d+1)*Fintype.card E := by simpa [Nat.mul_comm] using hh
    have hCast : ((∑ v : V, (row v).card : ℕ):ℝ) = (((d+1)*Fintype.card E : ℕ):ℝ) := by rw [hh']
    simpa [k,N] using hCast
  have hLoadAll : (∑ v : V, rankLoad x (row v)) = k*W := by
    have h := rigidity_total_row_loads edge x (d+1) hEdge
    simpa [k,W] using h
  have hLoadU : (∑ v ∈ U, rankLoad x (row v)) = U.card := by
    trans ∑ _v ∈ U,(1:ℝ)
    · exact Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
    · simp
  have hCapRow (v : V) : (d:ℝ)*rankLoad x (row v) ≤ (1+η)*(row v).card := by
    unfold rankLoad
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (s := row v) (fun e _ => hCa e)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using h
  have hUlower : (d:ℝ)*(U.card : ℝ) ≤ ∑ v ∈ U, ((row v).card : ℝ) := by
    have h (v : V) (hv : v ∈ U) : (d:ℝ) ≤ (row v).card := by exact_mod_cast hdeg v hv
    simpa [nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (fun v hv => h v hv)
  have hOther : (d:ℝ)*(k*W-U.card) ≤ (1+η)*(k*N-∑ v ∈ U, ((row v).card : ℝ)) := by
    have hLoad := Finset.sum_sdiff (f := fun v => rankLoad x (row v)) (Finset.subset_univ U)
    have hSize := Finset.sum_sdiff (f := fun v => ((row v).card : ℝ)) (Finset.subset_univ U)
    rw [hLoadAll,hLoadU] at hLoad
    rw [hDegAll] at hSize
    have hA : k*W-U.card = ∑ v ∈ Finset.univ \ U, rankLoad x (row v) := by linarith only [hLoad]
    have hB : k*N-(∑ v ∈ U, ((row v).card : ℝ)) =
        ∑ v ∈ Finset.univ \ U, ((row v).card : ℝ) := by linarith only [hSize]
    rw [hA,hB,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => hCapRow v)
  have hImprove : (k+η)*N ≥ k*(d:ℝ)*((d:ℝ)-η) := by
    have hCoeff := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (d:ℝ)) hη.le)
      (sub_nonneg.mpr hCard)
    have hReplace := mul_le_mul_of_nonneg_left hUlower (by linarith : 0≤1+η)
    have hWη : W=(d:ℝ)-η := by dsimp [η]; ring
    rw [hWη] at hOther
    dsimp [k] at *
    nlinarith only [hCoeff,hReplace,hOther]
  exact (not_lt_of_ge (rigidity_threshold (d:ℝ) η N hdR hη.le
    (hCard.trans hUBound) hImprove)) hSmall

#print axioms rigidity_positive_extreme_gap
end
end MatroidBounds
