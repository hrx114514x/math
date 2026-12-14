import Suite.PPTV15InductionState
import Suite.PPTV15NormalizedQuantitative
import Suite.PPTV15RestoredCompressionStep
import Suite.PPTV15ContinuousRationalReset
import Suite.PPTV15CoverWitness
import Suite.PPTV15WitnessSmallError

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
local notation "form" => LeanSuite.GlueV10.form

/-- The full induction step of §§2–5: construct one additional
factor, restore one common anchor, compress by a fixed rational
basis, and reset the exact requested exponents. -/
theorem actual_index_induction_succ (m L : ℕ) (S : PPTIndexState m (5*L+4)) :
    Nonempty (PPTIndexState (m+1) L) := by
  classical
  let R := Fin (64*(Fintype.card S.F*Fintype.card S.F))
  let H := R×R×S.F×S.F
  let α : S.A→ℂ := fun j => (S.a j:ℂ)
  let b : R→S.B := fun _ => Classical.choice (inferInstance : Nonempty S.B)
  let Y : Tensor R S.B := Pi.single b 1
  have Yne : Y≠0 := by
    intro h
    have e := congrFun h b
    simpa [Y] using e
  have count : Fintype.card R=64*(Fintype.card S.F*Fintype.card S.F) := by simp [R]
  obtain ⟨q₀,_⟩ := ordinary_exact_almostcover S.PB S.U α Y Yne S.cover count
  let Q := AllTests (R:=R) α S.U
  let D := R→S.A
  let J := Q×H
  let a₀ := ordinaryAnchor α S.U q₀
  have pp (t : ℝ) (ht : 0<t) (hte : t≤S.ε) := rational_ppt_chain_link _ (S.chain t ht hte)
  obtain ⟨Jc,δ,C,K,G,δp,C0,K0,G0,step⟩ :=
    actual_normalized_quantitative_transition (R:=R) S.a S.a_ne_zero S.U S.ratU q₀
      S.PA S.PB S.paH S.paI S.pbH S.pbI (fun i v => (S.paF i v).mpr)
      S.H S.Hnonneg (5*L+4) S.X S.ε S.C S.εpos S.Cnonneg
      (fun t ht hte => (pp t ht hte).1) (fun t ht hte => (pp t ht hte).2.1)
      (fun t ht hte => (pp (t:ℝ) ht hte).2.2.2) S.pair S.trace S.anchor
  let δ₀ := min δ S.ε
  have δ₀p : 0<δ₀ := lt_min δp S.εpos
  let Z (t : ℚ) := entryContract (Jc t) (partyTensorPower fun _ : R => S.X (t:ℝ))
  let X (t : ℚ) := normalizeAtAnchor (Z t) a₀
  have next (t : ℚ) (ht : 0<(t:ℝ)) (hte : (t:ℝ)≤δ₀) :
      RationalPPTChain (m+1) J (R→S.B) (X t) := by
    obtain ⟨p,w,l,e,_⟩ := step t ht (hte.trans (min_le_left _ _))
    have cc : RationalPPTLink (Jc t) := ⟨p,w,l,e⟩
    have old := S.chain (t:ℝ) ht (hte.trans (min_le_right _ _))
    have hZ : RationalPPTChain (m+1) J (R→S.B) (Z t) :=
      RationalPPTChain.cons cc (rational_ppt_chain_tensor (R:=R) _ old)
    exact rational_ppt_chain_normalize (Z t) hZ a₀ (ordinaryAnchor_coeffRat α S.U q₀)
  let k := 5*L
  obtain ⟨n,E,a,V,PA,hV,hPA,hcover,ε,C',H',he,C'0,H'0,step'⟩ :=
    actual_restored_compression_step S.PB S.pbH S.pbI α S.U q₀ S.cover count k (m+1)
      X δ₀ C K G δ₀p C0 K0 G0 next
      (fun t ht hte => (step t ht (hte.trans (min_le_left _ _))).2.2.2.2.2.2.2.2.1)
      (fun t ht hte => (step t ht (hte.trans (min_le_left _ _))).2.2.2.2.2.2.2.2.2.1)
      (fun t ht hte => (step t ht (hte.trans (min_le_left _ _))).2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht hte => (step t ht (hte.trans (min_le_left _ _))).2.2.2.2.2.2.2.2.2.2.2)
  let B' := Fin k→R→S.B
  let F' := Option (Fin k×H)
  let PB := restoredPairBob (R:=R) S.PB k
  let W (t : ℚ) := firstCompression (cplxRatBasis E) (partyTensorPower fun _ : Fin k => X t)
  obtain ⟨eps,hE,Z,hZ⟩ := rational_chain_fifth_power_reset W (fun j => (a j:ℂ)) PA PB
    (m+1) L ε C' H' he C'0 H'0 step'
  refine ⟨{
    A := Fin n
    B := B'
    F := F'
    a := a
    U := V
    PA := PA
    PB := PB
    ratU := hV
    paH := fun i => (hPA i).1
    paI := fun i => (hPA i).2.1
    pbH := fun i => (restoredPairBob_hermitian_idempotent S.PB S.pbH S.pbI k i).1
    pbI := fun i => (restoredPairBob_hermitian_idempotent S.PB S.pbH S.pbI k i).2
    paF := fun i => (hPA i).2.2
    cover := hcover
    X := Z
    ε := eps
    C := 32*C'
    H := H'
    εpos := hE
    Cnonneg := by positivity
    Hnonneg := H'0
    chain := fun t ht hte => (hZ t ht hte).1
    anchor := fun t ht hte => (hZ t ht hte).2.1
    trace := fun t ht hte => (hZ t ht hte).2.2.1
    pair := fun t ht hte => (hZ t ht hte).2.2.2
  }⟩

/-- All positive lengths and all requested positive error exponents:
the actual finite PPT geometric induction, not an assumed step. -/
theorem actual_index_induction (m L : ℕ) : Nonempty (PPTIndexState (m+1) L) := by
  induction m generalizing L with
  | zero => exact ⟨actual_tiles_induction_base L⟩
  | succ m ih =>
    obtain ⟨S⟩ := ih (5*L+4)
    exact actual_index_induction_succ (m+1) L S

/-- Kernel-certified nonseparable finite rational PPT compositions
of every positive length; this is still the rectangular composition,
not yet the single bistochastic channel packaging theorem. -/
theorem arbitrarily_long_rational_PPT_composition (m : ℕ) :
    ∃ A B : Type, ∃ fA : Fintype A, ∃ fB : Fintype B, ∃ dA : DecidableEq A, ∃ dB : DecidableEq B,
      ∃ X : Matrix (A×B) (A×B) ℂ, @RationalPPTChain (m+1) A B fA fB dA dB X ∧ ¬productSeparable X := by
  classical
  obtain ⟨S⟩ := actual_index_induction m 1
  let α : S.A→ℂ := fun j => (S.a j:ℂ)
  obtain ⟨c,hc,hw⟩ := cover_gives_actual_separable_witness S.U S.PA S.PB S.paH S.paI S.pbH S.pbI
    (fun i v => (S.paF i v).mpr) α S.cover
  let d := min S.ε (c/(2*((Fintype.card S.F:ℝ)*S.H+1)))
  have d0 : 0<d := lt_min S.εpos (by have hSH := S.Hnonneg; positivity)
  have dle : d≤S.ε := min_le_left _ _
  refine ⟨S.A,S.B,S.fA,S.fB,S.dA,S.dB,S.X d,S.chain d d0 dle,fun sep => ?_⟩
  have h := hw (S.X d) sep
  rw [anchor_matrix_expectation,S.anchor d d0 dle,Complex.one_re,mul_one] at h
  have z := Finset.sum_le_sum (s := (Finset.univ : Finset S.F)) (fun i _ => S.pair d d0 dle i)
  simp only [pow_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  have ct := h.trans z
  let K := (Fintype.card S.F:ℝ)*S.H
  have K0 : 0≤K := mul_nonneg (by positivity) S.Hnonneg
  have dm : d≤c/(2*(K+1)) := min_le_right _ _
  have bm : d*(2*(K+1))≤c := (le_div_iff₀ (show 0<2*(K+1) by positivity)).mp dm
  have hh : c≤K*d := by dsimp [K]; linarith
  have hnd := mul_nonneg K0 d0.le
  nlinarith

#print axioms actual_index_induction
#print axioms arbitrarily_long_rational_PPT_composition
end
end LeanSuite.PPTSlot
