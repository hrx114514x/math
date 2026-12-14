import Suite.PPTV24ActualThresholdCut
import Suite.PPTV24ThresholdBathActual
import Suite.PPTV24ProbeTensorPPTNecessity
import Suite.PPTV24ProbeDiamondPostcompose
import Suite.PPTV24ProbeTensorMarkovProperties
import Suite.PPTV24ProbeTensorComposition
import Suite.PPTV24ProbeTensorSeparable
import Suite.PPTV23ReversibleExponentHS
import Suite.PPTV24ProbeDiscreteCorollary
namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Kronecker Topology
noncomputable section
local notation "Mat" => fun A : Type => Matrix A A ℂ
local notation "J" => PPTChoi.choi
set_option maxHeartbeats 1000000

structure ExactPPTFarMarkov (m : ℕ) (ε : ℝ) where
  K : Type
  [f : Fintype K]
  [d : DecidableEq K]
  [nf : Nonempty K]
  P : ℝ→(Mat K→ₗ[ℂ]Mat K)
  zero : P 0=LinearMap.id
  comp : ∀ s t,P (s+t)=(P s).comp (P t)
  channel : ∀ t≥0,P t 1=1 ∧ (∀ X,(P t X).trace=X.trace) ∧ (J (P t)).PosSemidef
  symmetric : ∀ t,HSSelfAdjoint (P t)
  exact_ppt : ∀ t≥0, (ptWord (J (P t))).PosSemidef ↔ 1≤t
  continuous : Continuous (fun t => J (P t))
  primitive : Tendsto (fun t => J (P t)) atTop (𝓝 (J (depolarizeMap : Mat K→ₗ[ℂ]Mat K)))
  all_earlier_far : ∀ t : ℝ,0≤t → t≤m → ∀ F : Mat K→ₗ[ℂ]Mat K,
    (∀ X,(F X).trace=X.trace) → productSeparable (J F) → ¬ProjectiveDiamondLE (P t-F) (2-ε)

theorem probe_subsingleton_separable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Subsingleton A] (X : Matrix (A×A) (A×A) ℂ) (p : X.PosSemidef) : productSeparable X := by
  let a : A := Classical.choice ‹Nonempty A›
  let q := (a,a)
  have re : 0≤(X q q).re := by
    have h := p.2 (Pi.single q (1:ℂ))
    simpa [Matrix.mulVec_single_one,←Pi.single_star,single_dotProduct] using (Complex.le_def.mp h).1
  have im : star (X q q)=X q q := congrFun (congrFun p.1 q) q
  have eq : ((X q q).re:ℂ)=X q q := by apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp im]
  refine ⟨1,fun _ _ => 1,fun _ _ => 1,fun _ => (X q q).re,fun _ => re,?_⟩
  ext i j
  rw [Subsingleton.elim i q,Subsingleton.elim j q]
  simp [prodVec,pairOuter,eq]

theorem actual_exactPPT_far_reversible_Markov (m : ℕ) (hm : 2≤m) (ε : ℝ) (ep : 0<ε) (e2 : ε≤2) :
    Nonempty (ExactPPTFarMarkov m ε) := by
  obtain ⟨W⟩ := finite_reversible_Markov_clock m hm
  let B := W.K
  let P := expGenerator W.generator
  letI : Nontrivial B := by
    by_cases h : Nontrivial B
    · exact h
    · letI : Subsingleton B := not_nontrivial_iff_subsingleton.mp h
      exact False.elim (W.nonEB_at_m (probe_subsingleton_separable _ (W.channel m (Nat.cast_nonneg _)).2.2))
  obtain ⟨i,j,ij⟩ := exists_pair_ne B
  have neg : ¬(ptWord (J (P 0))).PosSemidef := by
    change ¬(ptWord (J (expGenerator W.generator 0))).PosSemidef
    rw [W.zero,ptWord_choi_identity_swap]
    simpa using bathAntisymmetric_notPSD i j ij 1 0 (by norm_num)
  obtain ⟨τ,τ0,τ1,cut⟩ := actual_continuous_PPT_cut P W.temporally_comp
    (fun t h => (W.channel t h).2.2) W.continuous 0 le_rfl W.ppt_at_one.posSemidef neg
  have mt : 0≤τ*m := mul_nonneg τ0.le (Nat.cast_nonneg _)
  have mtop : τ*(m:ℝ)≤m := mul_le_of_le_one_left (Nat.cast_nonneg _) τ1
  have nonEB : ¬productSeparable (J (P (τ*m))) := by
    intro h
    have q := probe_EB_postcompose (P (m-τ*m)) (P (τ*m)) (W.channel _ (sub_nonneg.mpr mtop)).2.2 h
    rw [←W.temporally_comp] at q
    exact W.nonEB_at_m (by simpa using q)
  have e : ¬productSeparable (probeChoiState (P (τ*m))) :=
    nonEB ∘ (productSeparable_probeChoi_iff _).mp
  obtain ⟨N,hN⟩ := probe_tensor_channel_diamond_amplification _ (W.channel _ mt).2.2
    (W.channel _ mt).2.1 e ε ep e2
  let n := N+1
  let K := trialTower B n
  let T (t : ℝ) := probeTensorChannel (P (τ*t)) n
  have comp (s t : ℝ) : T (s+t)=(T s).comp (T t) := by
    unfold T
    rw [mul_add,show P (τ*s+τ*t)=(P (τ*s)).comp (P (τ*t)) from W.temporally_comp _ _,probeTensorChannel_comp]
  have cp (t : ℝ) (ht : 0≤t) : (J (T t)).PosSemidef := by
    unfold T
    rw [probeTensorChannel,choi_mapFromChoi]
    exact trialPower_pos _ (W.channel _ (mul_nonneg τ0.le ht)).2.2 _
  have tp (t : ℝ) (ht : 0≤t) : ∀ X,(T t X).trace=X.trace :=
    probeTensorChannel_tp _ (W.channel _ (mul_nonneg τ0.le ht)).2.1 _
  refine ⟨{ K := K
            P := T
            zero := ?_
            comp := comp
            channel := ?_
            symmetric := ?_
            exact_ppt := ?_
            continuous := ?_
            primitive := ?_
            all_earlier_far := ?_ }⟩
  · unfold T
    rw [mul_zero,show P 0=LinearMap.id from W.zero,probeTensorChannel_id]
  · exact fun t ht => ⟨probeTensorChannel_unital _ (W.channel _ (mul_nonneg τ0.le ht)).1 _,tp t ht,cp t ht⟩
  · exact fun t => probeTensorChannel_selfAdjoint _ (expGenerator_hsSelfAdjoint _ W.selfAdjoint (τ*t)) _
  · intro t ht
    have hp := W.channel _ (mul_nonneg τ0.le ht)
    unfold T n
    rw [probeTensorChannel_PPT_iff _ hp.2.2 hp.2.1,cut _ (mul_nonneg τ0.le ht)]
    simpa using (mul_le_mul_left τ0 : τ*1≤τ*t ↔ 1≤t)
  · simp only [T,probeTensorChannel,choi_mapFromChoi]
    exact (trialPower_continuous n).comp (W.continuous.comp (continuous_const.mul continuous_id))
  · have r := W.primitive.comp ((tendsto_const_mul_atTop_of_pos τ0).mpr tendsto_id)
    have q := ((trialPower_continuous n).continuousAt (x:=J (depolarizeMap : Mat B→ₗ[ℂ]Mat B))).tendsto.comp r
    rw [←probeTensorChannel_depolarizing_choi (A:=B) n,probeTensorChannel,choi_mapFromChoi]
    simpa [T,P,probeTensorChannel,choi_mapFromChoi,Function.comp_def] using q
  · intro t ht tm F ft fs close
    let G := T (m-t)
    have hc := cp (m-t) (sub_nonneg.mpr tm)
    have gc := tp (m-t) (sub_nonneg.mpr tm)
    have q := probe_projective_diamond_postcompose G (T t-F) hc gc (2-ε) close
    rw [probe_comp_sub,←comp,sub_add_cancel] at q
    exact hN n (by dsimp [n]; omega) (G.comp F) (fun X => by change (T (m-t) (F X)).trace=X.trace; rw [gc,ft])
      (probe_EB_postcompose _ _ hc fs) q

#print axioms actual_exactPPT_far_reversible_Markov
end
end LeanSuite.PPTSlot
