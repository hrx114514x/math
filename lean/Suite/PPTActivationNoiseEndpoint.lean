import Suite.PPTActivationRepresentedNoise
import Suite.PPTActivationParallelRepetition
import Suite.PPTActivationRazRates
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame
open PPTActivationRepresented
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4400000
variable {A B D X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype D] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq X] [DecidableEq Y]
  [DecidableEq L] [DecidableEq M] [Nonempty A] [Nonempty B]

theorem repeated_two_PPT_links_have_pure_image
    (L : Matrix (A×D) (A×D) ℂ) (G : Matrix (D×B) (D×B) ℂ) (p : PPTChoiPositive L) (q : PPTChoiPositive G) (j : ℕ) :
    LocalPPTPureImage (partyTensorPower (fun _ : Fin j=>entryContract L G)) := by
  obtain ⟨F,H,f,h,eq⟩:=rectangular_tensor_local_PPT_representation (I:=Fin j) L G p q
  refine ⟨Fin j→D,Fin j→D,inferInstance,inferInstance,inferInstance,inferInstance,
    F,H,fun i=>if i.1=i.2 then 1 else 0,f,h,?_⟩
  rw [←eq,omegaProjector_rank_one]
  rfl

/-- Actual noisy repeated state, true game score and normalized trace with
a local-PPT pure-state representation. The positive number s is any verified
upper bound on the classical repeated value, not a new zero-key axiom. -/
theorem original_two_link_powered_noise_snapshot
    (F : Matrix (A×D) (A×D) ℂ) (G : Matrix (D×B) (D×B) ℂ)
    (f : PPTChoiPositive F) (g : PPTChoiPositive G)
    (R : Matrix (A×B) (A×B) ℂ) (rep : R=entryContract F G) (rt : R.trace=1)
    (win : X→Y→L→M→Prop) (q : X→Y→ℝ) (qm : ∑ x,∑ y,q x y=1) (q0 : ∀ x y,0≤q x y)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (perf : ∀ x y a b,¬win x y a b→weight R (U x a) (V y b)=0)
    (j : ℕ) (s : ℝ) (s0 : 0<s) (s1 : s<1)
    (classCap : ∀ f' g',deterministicGameScore (allWinRepeated j win) (independentQuestions j q) f' g'≤s) :
    let Ω := partyTensorPower (fun _ : Fin j=>R)
    let C := convexNoiseMix (Real.sqrt s) Ω finiteMaximallyMixed
    let W := winningObservable (allWinRepeated j win) (independentQuestions j q) (repeatedPOVM j U) (repeatedPOVM j V)
    C.trace=1 ∧ C.PosDef ∧ PPTChoiPositive C ∧ LocalPPTPureImage C ∧
      (∃ h : (C-finiteMaximallyMixed).IsHermitian, finiteHermitianTraceDistance C finiteMaximallyMixed h≤Real.sqrt s) ∧
      Real.sqrt s≤(W*C).trace.re ∧ (Real.sqrt s)⁻¹≤(W*C).trace.re/s := by
  dsimp only
  let Ω := partyTensorPower (fun _ : Fin j=>R)
  let M₀ : Matrix ((Fin j→A)×(Fin j→B)) ((Fin j→A)×(Fin j→B)) ℂ := finiteMaximallyMixed
  let C := convexNoiseMix (Real.sqrt s) Ω M₀
  let W := winningObservable (allWinRepeated j win) (independentQuestions j q) (repeatedPOVM j U) (repeatedPOVM j V)
  have tr : Ω.trace=1 := by simp [Ω,partyTensorPower_trace,rt]
  have rp : PPTChoiPositive R := by
    rw [rep]
    exact entryContract_ppt _ _ f.1 g.1 g.2
  have op : PPTChoiPositive Ω := by
    refine ⟨partyTensorPower_pos _ (fun _=>rp.1),?_⟩
    change (ptWord (partyTensorPower (fun _ : Fin j=>R))).PosSemidef
    rw [ptWord_partyTensorPower]
    exact partyTensorPower_pos _ (fun _=>rp.2)
  have c1 : Real.sqrt s<1 := by simpa using Real.sqrt_lt_sqrt s0.le s1
  have m0 : M₀.PosSemidef := finite_maxmix_posDef.posSemidef
  have tc : C.trace=1 := convex_noise_mix_trace Ω M₀ tr finite_maxmix_trace _
  obtain ⟨cd,cp⟩ := mix_maximally_mixed_PPT Ω op (Real.sqrt s) (Real.sqrt_nonneg _) c1
  have repr : LocalPPTPureImage Ω := by
    change LocalPPTPureImage (partyTensorPower (fun _ : Fin j=>R))
    rw [rep]
    exact repeated_two_PPT_links_have_pure_image F G f g j
  have cr : LocalPPTPureImage C := local_PPT_pure_images_convex Ω M₀ repr represented_maximally_mixed _
    (Real.sqrt_nonneg _) c1.le
  let h := cd.isHermitian.sub m0.1
  have distance : finiteHermitianTraceDistance C M₀ h≤Real.sqrt s :=
    convex_noise_trace_distance_bound Ω M₀ op.1 m0 tr finite_maxmix_trace _ (Real.sqrt_nonneg _) c1.le h
  have wp : W.PosSemidef := winning_observable_pos _ _
    (fun x y=>Finset.prod_nonneg (fun i _=>q0 (x i) (y i))) _ _
      (fun x=>PPTActivationEncoding.assigned_tensor_povm _ (fun i=>u (x i)))
      (fun y=>PPTActivationEncoding.assigned_tensor_povm _ (fun i=>v (y i)))
  have wins : (W*Ω).trace.re=1 := repeated_quantum_score_exactly_one _ _ qm U V u v R rt perf j
  obtain ⟨score,ratio⟩ := noise_mixture_score_and_ratio Ω M₀ W m0 wp wins s s0 s1.le
  exact ⟨tc,cd,cp,cr,⟨h,distance⟩,score,ratio⟩

#print axioms original_two_link_powered_noise_snapshot
end
end PPTActivationSchmidt
