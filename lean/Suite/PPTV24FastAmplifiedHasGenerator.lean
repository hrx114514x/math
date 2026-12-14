import Suite.PPTV24FastThresholdHasGenerator
import Suite.PPTV24TensorChoiGenerator
import Suite.PPTV24FastResetAmplifiedFar

namespace LeanSuite.PPTSlot
attribute [local instance] ExactPPTFarMarkov.f ExactPPTFarMarkov.d ExactPPTFarMarkov.nf
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
local notation "Mat" => fun A : Type => Matrix A A ℂ
local notation "J" => PPTChoi.choi
set_option maxHeartbeats 2500000
theorem finite_fast_reset_clock_amplified_far_generator (m : ℕ) (hm : 2≤m)
    (a ε : ℝ) (ap : 0≤a) (ep : 0<ε) (e2 : ε≤2) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ, a<γ*W.τ ∧
      ∃ N : ℕ, 0<N ∧ ∃ H : ExactPPTFarMarkov m ε,
        (∃ ek : H.K=trialTower W.K N,
          ∀ t : ℝ, HEq (H.P t) (probeTensorChannel (W.unitClock t) N)) ∧
        ∃ Gh : Mat H.K→ₗ[ℂ]Mat H.K, HasChoiGenerator H.P Gh ∧ HSSelfAdjoint Gh := by
  let γ := 2*(a+1)
  have gp : 0<γ := by dsimp [γ]; linarith
  obtain ⟨W,WG,hWG,_⟩ := finite_fast_reset_exact_threshold_has_generator m hm γ gp
  have half : γ/2<γ*W.τ := by linarith [mul_lt_mul_of_pos_left W.time_lo gp]
  have av : a<γ/2 := by dsimp [γ]; linarith
  have hg := av.trans half
  have nonEB : ¬productSeparable (probeChoiState (W.unitClock (m:ℝ))) :=
    W.late ∘ (productSeparable_probeChoi_iff _).mp
  have cm := W.unitClock_channel gp.le (m:ℝ) (Nat.cast_nonneg _)
  obtain ⟨N,hN⟩ := probe_tensor_channel_diamond_amplification _ cm.2.2 cm.2.1 nonEB ε ep e2
  let n := N+1
  let K := trialTower W.K n
  let T (t : ℝ) := probeTensorChannel (W.unitClock t) n
  have comp (s t : ℝ) : T (s+t)=(T s).comp (T t) := by
    unfold T
    rw [W.unitClock_comp,probeTensorChannel_comp]
  have cp (t : ℝ) (ht : 0≤t) : (J (T t)).PosSemidef := by
    unfold T
    rw [probeTensorChannel,choi_mapFromChoi]
    exact trialPower_pos _ (W.unitClock_channel gp.le t ht).2.2 _
  have tp (t : ℝ) (ht : 0≤t) : ∀ X,(T t X).trace=X.trace :=
    probeTensorChannel_tp _ (W.unitClock_channel gp.le t ht).2.1 _
  let H : ExactPPTFarMarkov m ε := {
    K := K
    P := T
    zero := by unfold T; rw [W.unitClock_zero,probeTensorChannel_id]
    comp := comp
    channel := fun t ht => ⟨probeTensorChannel_unital _ (W.unitClock_channel gp.le t ht).1 _,tp t ht,cp t ht⟩
    symmetric := fun t => probeTensorChannel_selfAdjoint _ (W.unitClock_HS t) _
    exact_ppt := by
      intro t ht
      have hp := W.unitClock_channel gp.le t ht
      unfold T n
      rw [probeTensorChannel_PPT_iff _ hp.2.2 hp.2.1]
      exact W.exact_ppt t ht
    continuous := by
      simp only [T,probeTensorChannel,choi_mapFromChoi]
      exact (trialPower_continuous n).comp W.unitClock_cont
    primitive := by
      have q := ((trialPower_continuous n).continuousAt
        (x:=J (depolarizeMap : Mat W.K→ₗ[ℂ]Mat W.K))).tendsto.comp (W.unitClock_primitive gp)
      rw [←probeTensorChannel_depolarizing_choi (A:=W.K) n,probeTensorChannel,choi_mapFromChoi]
      simpa [T,probeTensorChannel,choi_mapFromChoi,Function.comp_def] using q
    all_earlier_far := by
      intro t ht tm F ft fs close
      let G := T (m-t)
      have hc := cp (m-t) (sub_nonneg.mpr tm)
      have gc := tp (m-t) (sub_nonneg.mpr tm)
      have q := probe_projective_diamond_postcompose G (T t-F) hc gc (2-ε) close
      rw [probe_comp_sub,←comp,sub_add_cancel] at q
      exact hN n (by dsimp [n]; omega) (G.comp F) (fun X => by change (T (m-t) (F X)).trace=X.trace; rw [gc,ft])
        (probe_EB_postcompose _ _ hc fs) q }
  have hTG := probeTensor_has_selfAdjoint_choiGenerator W.unitClock WG n hWG W.unitClock_HS
  exact ⟨γ,gp,W,hg,n,by dsimp [n]; omega,H,⟨rfl,fun _ => HEq.rfl⟩,hTG⟩

#print axioms finite_fast_reset_clock_amplified_far_generator
end
end LeanSuite.PPTSlot
