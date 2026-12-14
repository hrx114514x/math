import Suite.PPTV24ProbeActualCompleteness
namespace LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ
local notation "P" => probeOutcome A × probeOutcome B

theorem nonempty_normalizedProductSep : (normalizedProductSep A B).Nonempty := by
  let d : ℝ := Fintype.card (A×B)
  have hp : 0<d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos
  refine ⟨d⁻¹•(1:C),?_,?_⟩
  · exact productSeparable_nonneg_smul _
      (by
        rw [←Matrix.one_kronecker_one (m:=A) (n:=B)]
        exact psd_kronecker_productSeparable _ _ Matrix.PosSemidef.one Matrix.PosSemidef.one)
        _ (inv_nonneg.mpr hp.le)
  · have dn : d≠0 := hp.ne'
    simp only [Matrix.trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Matrix.trace_one,Complex.natCast_re]
    change d⁻¹*d=1
    exact inv_mul_cancel₀ dn

theorem actual_product_probe_amplification (ω : C) (hω : ω.PosSemidef)
    (tω : ω.trace.re=1) (ent : ¬productSeparable ω) (η : ℝ) (η0 : 0<η) :
    ∃ (z : P→ℝ) (θ : ℝ) (N : ℕ), (∀ i,0≤z i ∧ z i≤1) ∧
      ∀ n : ℕ, N≤n →
        (1-η < actualProbeAccept z (θ*n) n (trialPower ω n) 0) ∧
        ∀ X : trialMatrix A B n, productSeparable X → X.trace.re=1 →
          actualProbeAccept z (θ*n) n X 0<η := by
  obtain ⟨z,q,p,pq,hz,pp,sep⟩ := actual_product_probe_separating_score ω hω.isHermitian tω ent
  obtain ⟨σ,hσ⟩ := nonempty_normalizedProductSep (A:=A) (B:=B)
  let θ := (q+p)/2
  have prob0 (Y : C) (hY : Y.PosSemidef) (i : P) : 0≤probeLawLinear Y i :=
    productProbeLaw_nonneg Y hY i.1 i.2
  have sum1 : ∑ i,probeLawLinear ω i=1 := by
    change (∑ i : P,productProbeLaw ω i.1 i.2)=1
    rw [Fintype.sum_prod_type,productProbeLaw_sum,tω]
  have q0 : 0≤q := (Finset.sum_nonneg
    (fun i _ => mul_nonneg (prob0 σ (probe_local_nonnegative σ hσ.1) i) (hz i).1)).trans (sep σ hσ)
  have p1 : p≤1 := by
    rw [← pp,←sum1]
    exact Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (prob0 ω hω i) (hz i).2)
  have qθ : q<θ := by dsimp [θ]; linarith
  have θp : θ<p := by dsimp [θ]; linarith
  obtain ⟨ρ,r0,r1,sound⟩ := actual_adversary_exponential z q θ q0 qθ (θp.le.trans p1) hz sep
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).eventually_lt_const η0)
  let K : P→ℝ := fun i => probeLawLinear ω i
  have means : (∑ i,K i*(1-z i))=1-p := by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
    rw [sum1,pp]
  obtain ⟨N₁,hN₁⟩ := adaptive_score_arbitrarily_small_error (fun (_ : Unit) => K)
    (fun _ _ => ()) (fun i => 1-z i) (fun _ i => prob0 ω hω i) (fun _ => sum1)
    (fun i => sub_nonneg.mpr (hz i).2) (fun i => sub_le_self _ (hz i).1)
    (1-p) (1-θ) η (by linarith) (by linarith) (by linarith) η0
    (fun _ => means.le)
  refine ⟨z,θ,max N₀ N₁,hz,?_⟩
  intro n hn
  constructor
  · rw [actual_trusted_law ω hω.isHermitian]
    have e := adaptiveProbe_complement K (prob0 ω hω) sum1 z (θ*n) n 0 0
    have conv : (n:ℝ)+0+0-θ*n=(1-θ)*n := by ring
    rw [conv] at e
    have d := hN₁ n ((le_max_right _ _).trans hn) ()
    linarith
  · intro X hx tx
    exact (sound n X hx tx).trans_lt (hN₀ n ((le_max_left _ _).trans hn))

#print axioms actual_product_probe_amplification
end
end LeanSuite.PPTSlot
