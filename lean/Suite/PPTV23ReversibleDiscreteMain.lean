import Suite.PPTV23NoisyOrbitSeparable
import Suite.PPTV23ReversibleNoisySquare
import Suite.PPTV23ReversibleDiscreteShortest
import Suite.PPTV22SingleRational

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
local notation "Mat" => (fun A : Type => Matrix A A ℂ)
local notation "J" => PPTChoi.choi

theorem square_iterPositive {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (G : Mat A→ₗ[ℂ]Mat A) (n : ℕ) :
    iterPositive (G.comp G) n=iterPositive G (2*n+1) := by
  have eq (m : ℕ) : mapPower0 (G.comp G) m=mapPower0 G (2*m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [mapPower0,ih,show 2*(m+1)=2*m+2 by omega,mapPower0_add]
      simp [mapPower0]
  rw [←mapPower0_succ_iter (G.comp G) n,←mapPower0_succ_iter G (2*n+1)]
  exact (eq (n+1)).trans
    (show mapPower0 G (2*(n+1))=mapPower0 G ((2*n+1)+1) by congr 1)

/-- Original reversible discrete corollary. The indexing is zero-based: power
n+1 is not EB, despite positive definite Choi and positive semidefinite HS
supermatrix, but some larger finite power is EB. -/
theorem reversible_discrete_PPT_index_unbounded (n : ℕ) :
    ∃ K : Type,∃ f : Fintype K,∃ d : DecidableEq K,
      ∃ T : Mat K→ₗ[ℂ]Mat K, T 1=1 ∧ (∀ X,(T X).trace=X.trace) ∧
      (J T).PosDef ∧ ptWord (J T)=J T ∧ ptLabel (J T)=J T ∧
      HSSelfAdjoint T ∧ (superMatrix T).PosSemidef ∧
      ¬productSeparable (J (iterPositive T n)) ∧ ∃ k, productSeparable (J (iterPositive T k)) := by
  let a := 2*n+1
  obtain ⟨A,fA,dA,F,fu,ft,fp,fw,fl,fr,fn,_⟩ := arbitrarily_large_exact_rational_PPT_index a
  letI := fA
  letI := dA
  letI : Nonempty A := by
    by_cases h : Nonempty A
    · exact h
    · letI : IsEmpty A := not_nonempty_iff.mp h
      exact False.elim (fn (by
        have e : J (iterPositive F a)=0 := by ext p; exact (IsEmpty.false p.1).elim
        rw [e]
        exact productSeparable_zero))
  let R := mapFromChoi (hsAdjointChoi (J F))
  have rev : hsAdjointChoi (J F)=J R := (choi_mapFromChoi _).symm
  obtain ⟨ru,rt,rp⟩ := adjoint_bistochastic_rational F fu ft ⟨fp,fw,fl,fr⟩
  let I := Fin (a+2)
  let H := fun _ : I => A
  let K := Σ i,H i
  letI : Nonempty K := ⟨⟨0,Classical.choice ‹Nonempty A›⟩⟩
  let w : ℝ := 1/4
  let B : I→I→(Mat A→ₗ[ℂ]Mat A) := lineBlocks w F R
  let G := assembledBlockLinearMap H B
  obtain ⟨gu,gt⟩ := lineBalanced (N:=a+1) w F R fu ru ft rt
  obtain ⟨gp,gw,gl⟩ := line_PPT (N:=a+1) w (by norm_num [w]) (by norm_num [w]) F R ⟨fp,fw,fl,fr⟩ rp
  have gh : HSSelfAdjoint G := lineHS w F R rev
  let j : I := Fin.last (a+1)
  have ff : dependentBlockPow H B a 0 j = (w:ℂ)^(a+1)•iterPositive F a := by
    exact dependent_path_exact_forward B F (w:ℂ)
      (fun i j h => lineNoShort w F R i j h) (fun i j h => lineForward w F R i j h) a 0 j (by simp [j])
  have gn : ¬productSeparable (J (iterPositive G a)) := by
    intro bad
    rw [show G = assembledBlockLinearMap H B from rfl,assembled_positive_power] at bad
    have e := assembled_choi_separable_blocks H _ bad 0 j
    rw [ff,choi_smul_linear,← Complex.ofReal_pow,
      productSeparable_positive_scale_iff _ _ (pow_pos (by norm_num [w] : 0<w) _)] at e
    exact fn e
  obtain ⟨t,t0,t1,late⟩ := mixDepolarize_nonEB G gu gt a gn
  let U := mixDepolarize G t
  let T := U.comp U
  have hs := mixDepolarize_selfadjoint G gh t
  obtain ⟨u0,tr0⟩ := mixDepolarize_balanced G gu gt t
  obtain ⟨w0,l0⟩ := mixDepolarize_pt G gw gl t
  have e : T=mixDepolarize (G.comp G) (t^2) := by
    change iterPositive (mixDepolarize G t) 1=_
    exact mixDepolarize_power G gu gt t 1
  have two : (J (G.comp G)).PosSemidef := by
    rw [entryContract_from_Choi]
    exact entryContract_psd _ _ gp gp
  have tp : (J T).PosDef := by
    rw [e]
    exact positive_choi_noise _ two _ (by positivity) (pow_lt_one₀ t0.le t1 (by decide))
  have pt : ptLabel (J T)=J T ∧ ptWord (J T)=J T := by
    change ptLabel (J (U.comp U))=J (U.comp U) ∧ ptWord (J (U.comp U))=J (U.comp U)
    simp only [entryContract_from_Choi]
    exact entryContract_both_pt_fixed _ _ l0 w0
  have fin : ∃ k,productSeparable (J (iterPositive T k)) := by
    rw [e]
    exact (noisyOrbit_finite_EB _ two (by change G (G 1)=1; rw [show G 1=1 from gu,gu]) (fun X => (gt (G X)).trans (gt X))
      (t^2) (by positivity) (pow_lt_one₀ t0.le t1 (by decide))).exists
  have tu : T 1=1 := by
    change U (U 1)=1
    rw [show U 1=1 from u0,u0]
  have tt (X : Mat K) : (T X).trace=X.trace := by
    change (U (U X)).trace=X.trace
    exact (tr0 (U X)).trans (tr0 X)
  refine ⟨K,inferInstance,inferInstance,T,tu,tt,tp,pt.2,pt.1,
    square_hs U hs,square_superMatrix_positive U hs,?_,fin⟩
  rw [show T=U.comp U from rfl,square_iterPositive]
  exact late

#print axioms reversible_discrete_PPT_index_unbounded
end
end LeanSuite.PPTSlot
