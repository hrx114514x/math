import Suite.PPTV24ProbeOperationalMain
import Suite.PPTV24ProbeBinaryEffect
import Suite.PPTV24ProbeTraceDual
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ

theorem trialPower_trace (ω : C) (n : ℕ) : (trialPower ω n).trace=ω.trace^n := by
  induction n with
  | zero =>
    have hA : Fintype.card (trialTower A 0)=1 := rfl
    have hB : Fintype.card (trialTower B 0)=1 := rfl
    simp [trialPower,Matrix.trace,Matrix.diag_apply,hA,hB]
  | succ n ih =>
    let c := Equiv.prodProdProdComm A (trialTower A n) B (trialTower B n)
    have e : (trialPower ω (n+1)).trace=ω.trace*(trialPower ω n).trace := by
      simp only [Matrix.trace, Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
      rw [←Fintype.sum_prod_type (f:=fun p : (trialTower A n×trialTower B n)×(A×B) =>
         ω p.2 p.2*trialPower ω n p.1 p.1)]
      exact Fintype.sum_equiv (c.trans (Equiv.prodComm _ _)) _ _ (fun i => rfl)
    rw [e,ih,pow_succ']

theorem actual_probe_tensor_trace_distance (ω : C) (hω : ω.PosSemidef)
    (tω : ω.trace.re=1) (ent : ¬productSeparable ω) (ε : ℝ) (ep : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ X : trialMatrix A B n,
      productSeparable X → X.trace.re=1 → 2-ε<nuclearSize (trialPower ω n-X) := by
  obtain ⟨z,θ,N,_,h⟩ := actual_product_probe_amplification ω hω tω ent (ε/4) (by linarith)
  refine ⟨N,?_⟩
  intro n hn X hx tx
  let Q := probeTrialEffect z (θ*n) true n 0
  let R := probeTrialEffect z (θ*n) false n 0
  have q : Q.PosSemidef := probeTrialEffect_psd _ _ _ _ _
  have r : R.PosSemidef := probeTrialEffect_psd _ _ _ _ _
  have hsum : Q+R=1 := probeTrialEffect_complement _ _ _ _
  have v := probe_binary_trace_duality Q R (trialPower ω n-X) q r hsum
  have accept := (h n hn).1
  have reject := (h n hn).2 X hx tx
  have tω' : ω.trace=1 := by
    have im : star ω.trace=ω.trace := by rw [←Matrix.trace_conjTranspose,hω.isHermitian.eq]
    apply Complex.ext <;> simp [tω,Complex.conj_eq_iff_im.mp im]
  have tp : (trialPower ω n).trace.re=1 := by rw [trialPower_trace,tω']; simp
  have eq : (Q-R)=Q+Q-1 := by rw [←hsum]; abel
  have qA : (Q*trialPower ω n).trace.re=actualProbeAccept z (θ*n) n (trialPower ω n) 0 :=
    probeTrialEffect_acceptance _ _ _ _ _
  have qX : (Q*X).trace.re=actualProbeAccept z (θ*n) n X 0 :=
    probeTrialEffect_acceptance _ _ _ _ _
  rw [eq,Matrix.mul_sub] at v
  simp only [Matrix.sub_mul,Matrix.add_mul,one_mul,Matrix.trace_sub,Matrix.trace_add,
    Complex.sub_re,Complex.add_re,qA,qX,tp,tx] at v
  linarith

#print axioms actual_probe_tensor_trace_distance
end
end LeanSuite.PPTSlot
