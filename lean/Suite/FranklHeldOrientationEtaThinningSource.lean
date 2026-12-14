import Suite.FranklHeldOrientationEtaThinning
import Suite.FranklHeldOrientationBinomialTiltEightPhysical
import Suite.FranklHeldOrientationPhysicalCountChannel

namespace FranklHeldOrientationEtaThinning
open Set Real Finset
open FranklV22YZEarlyCountCurvature FranklHeldOrientationBinomialTiltEight
open FranklV22YZExteriorHistoricalSeed FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorLiteralConditionalCategory FranklHeldOrientationPhysicalCountChannel
open Classical
noncomputable section

def sourceThinning (j : ℕ) : ℝ := (1/2:ℝ)^j

def positiveCountOne (p : ℝ) : ℝ := seedQ p 1/(seedQ p 1+seedQ p 2)

theorem positive_count_one_closed_form {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    positiveCountOne p=2*(1-p)/(2-p) := by
  have S : 0<seedQ p 1+seedQ p 2 := add_pos (seed_pos p P 1) (seed_pos p P 2)
  have D : 0<2-p := by linarith [P.2]
  unfold positiveCountOne
  apply (div_eq_div_iff S.ne' D.ne').2
  norm_num [seedQ,Fin.ext_iff]
  <;> ring

theorem positive_count_one_inside {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    positiveCountOne p∈Ioo (0:ℝ) 1 := by
  have Q := seed_pos p P 1
  have R := seed_pos p P 2
  exact ⟨div_pos Q (add_pos Q R), (div_lt_one (add_pos Q R)).2 (by linarith)⟩

theorem exact_positive_count_absence (j : ℕ) (P : Fin 3→ℝ)
    (Psum : ∑ i,P i=1) (P0 : P 0=0) :
    1-(∑ i,P i*sourceSeedPresence j i)=sourceThinning j*P 1 := by
  rw [Fin.sum_univ_three] at Psum ⊢
  norm_num [sourceThinning,sourceSeedPresence,Fin.ext_iff,P0] at Psum ⊢
  linarith only [Psum]

theorem actual_positive_count_posterior_eta (j : ℕ) (J : j≠0)
    (p x : ℝ) (P : p∈Ioo (0:ℝ) 1) (X : x∈Icc (0:ℝ) 1) :
    KL (sourceThinning j*x) (sourceThinning j*positiveCountOne p) ≤
      eta (sourceThinning j) (positiveCountOne p)*KL x (positiveCountOne p) := by
  have A : sourceThinning j∈Ioo (0:ℝ) 1 :=
    ⟨pow_pos (by norm_num) _,pow_lt_one₀ (by norm_num) (by norm_num) J⟩
  exact actual_eta_thinning _ _ _ A (positive_count_one_inside P) X

theorem actual_positive_g_fibre_absence_eta {A R : Type*} [Fintype A] [Fintype R] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (J : j≠0) (i : Fin M)
    (obs : A×A→R) (df : (A×A)×(Fin j→A×A)) (b : R)
    (G : ∀ a,obs a=b → countBit (H a.1 i) (H a.2 i)≠0)
    (r : ℝ) (rI : r∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let o := obs ∘ Prod.fst
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    let u := retainedHighPoolBit (j:=j) H i
    0<commonMass w o b →
    KL (categoryLaw w o df u b false) (sourceThinning j*positiveCountOne r) ≤
      eta (sourceThinning j) (positiveCountOne r) *
        KL (categoryLaw w o df c b 1) (positiveCountOne r) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := obs ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘
      (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let u := retainedHighPoolBit (j:=j) H i
  let P := categoryLaw w o df c b
  let Q := categoryLaw w o df u b
  change 0<commonMass w o b → KL (Q false) (sourceThinning j*positiveCountOne r) ≤
    eta (sourceThinning j) (positiveCountOne r)*KL (P 1) (positiveCountOne r)
  intro B
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have C := common_law_exact_factor w o df W.1 W.2
  have P0 : P 0=0 := by
    unfold P categoryLaw oneReturnEvent
    apply sum_eq_zero
    intro z _
    by_cases Z : c z=0
    · rw [if_pos Z]
      have No : o z≠b := fun h => G z.1 h Z
      have E := C.2.2.2.2.1 b z
      rw [show commonJoint w o b z=0 by simp [commonJoint,No]] at E
      exact (mul_eq_zero.mp E).resolve_left B.ne'
    · simp [Z]
  have Psum : ∑ k,P k=1 := categoryLaw_normalized w W.1 W.2 o df c b
  have Pn (k) : 0≤P k := by
    unfold P categoryLaw oneReturnEvent
    apply sum_nonneg
    intro z _
    split
    · exact C.2.2.1 b z
    · exact le_rfl
  have PI : P 1∈Icc (0:ℝ) 1 := by
    rw [Fin.sum_univ_three,P0] at Psum
    exact ⟨Pn 1,by linarith only [Psum,Pn 2]⟩
  have Qs := categoryLaw_normalized w W.1 W.2 o df u b
  change (∑ k,Q k)=1 at Qs
  rw [Fintype.sum_bool] at Qs
  have E : Q false=1-Q true := by linarith only [Qs]
  have V := actual_posterior_count_drives_pool p p0 p1 d H X i j J obs df b B
  change Q true=∑ k,P k*sourceSeedPresence j k at V
  rw [E,V,exact_positive_count_absence j P Psum P0]
  exact actual_positive_count_posterior_eta j J r (P 1) rI PI

end
end FranklHeldOrientationEtaThinning
#print axioms FranklHeldOrientationEtaThinning.actual_positive_g_fibre_absence_eta
