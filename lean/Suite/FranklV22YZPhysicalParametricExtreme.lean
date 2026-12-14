import Suite.FranklV22YZSecondPhysicalPayment
import Suite.FranklV22YZAffineTwoExtremeBands
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZEndpointSharpActual
open FranklV22YZExteriorPrices
open scoped BigOperators

theorem actual_low_exterior_payment_of_margin {I : Type*} [Fintype I] (w x : I→ℝ) (P M : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (hP : ∀ t : ℝ,(gAbove w x t)^2+(gBelow w x t)^2/(1-aAbove w x t)≤P)
    (hAff : ∀ i j,FranklV22YZExteriorGram.D (x i) (x j)≤
      0.1898*g (x i)*g (x j)+0.1259*Jsharp2 (x i) (x j))
    (hMargin : ∀ p∈officialPackedRows,∀ y∈Icc (0:ℝ) 1,M<realPlane p y) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    M*(BE:ℝ)<
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*P-
      (9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  dsimp only
  let m := WAvg w x
  let e := WAvg w (fun i=>h (x i))
  let D := FranklV22YZActualExteriorDebit.debit w x
  let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
  let j0 := jMoment w x
  let q := WAvg w (fun i=>qRate (x i))
  obtain ⟨p,hPck,hp,Lf,Rf,Lq,Rq⟩ := source_moments_fit w x hw hx hm.2
  have BF := FranklV22YZActualExteriorDebit.actual_debit_le_box_chord w x _ _ hw hx Lf Rf
  change D≤fChord p w x at BF
  have SF := source_chord_nonneg (p.box.fl:ℝ) (p.box.fr:ℝ) (WAvg w (fun i=>f (x i))) Lf Rf
  have hF : 0≤fChord p w x := (sq_nonneg _).trans SF
  have hquad : 2*j0^2≤J := actual_sharp_receiver w x hw hx
  have hg0 : gAbove w x 0=WAvg w (fun i=>g (x i)) := by
    unfold gAbove
    simp [fun i=>(hx i).1]
  have hl0 : gBelow w x 0=0 := by
    unfold gBelow WAvg
    simp [fun i=>(hx i).1]
  have hG := hP 0
  rw [hg0,hl0,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at hG
  have PN : 0≤P := (sq_nonneg _).trans hG
  have Aff : (D-0.1898*P)/0.1259≤J := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<0.1259)).2
    have K : D≤0.1898*(WAvg w (fun i=>g (x i)))^2+0.1259*J := by
      rw [show D = ∑ i,∑ j,w i*w j*FranklV22YZExteriorGram.D (x i) (x j) from
        FranklV22YZActualExteriorDebit.actual_debit_kernel w x]
      calc
        _ ≤ ∑ i,∑ j,w i*w j*(0.1898*g (x i)*g (x j)+0.1259*Jsharp2 (x i) (x j)) :=
          sum_le_sum (fun i _=>sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hAff i j) (mul_nonneg (hw i) (hw j))))
        _ = _ := by
          unfold J WAvg
          simp_rw [mul_add,sum_add_distrib]
          have F : ∑ i,∑ j,w i*w j*(0.1259*Jsharp2 (x i) (x j)) =
              0.1259*∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro i _
            rw [mul_sum]
            apply sum_congr rfl
            intro j _
            ring
          rw [F]
          congr 1
          rw [pow_two,mul_sum,mul_sum]
          apply sum_congr rfl
          intro i _
          rw [←mul_assoc,mul_sum,sum_mul]
          apply sum_congr rfl
          intro j _
          ring
    linarith only [K,mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ)≤0.1898)]
  have qL : (0:ℝ)≤(p.box.ql:ℝ) := by
    simp only [planeOK,Bool.and_eq_true] at hp
    have T : decide (0≤p.box.fl ∧ p.box.fl<p.box.fr ∧ 0≤p.box.ql ∧ p.box.ql<p.box.qr ∧ p.moments.length=8)=true := by tauto
    exact Rat.cast_nonneg.mpr (of_decide_eq_true T).2.2.1
  have el : 0≤markEll w x := by
    unfold markEll WAvg
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    change 0≤(if x i≤0.02 then 1-x i else 0)
    split <;> first | exact sub_nonneg.mpr (hx i).2 | exact le_rfl
  have lk : 0≤markLeak w x := by
    unfold markLeak WAvg
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    change 0≤(if x i≤0.02 then x i else 0)
    split <;> first | exact (hx i).1 | exact le_rfl
  have hDual := actual_integrated_dual_bound p w x P hp hw hW hx hm he ⟨Lf,Rf⟩ ⟨Lq,Rq⟩ PN
    (fun t _=>hP (t.cut:ℝ)) (fun t _=>(hold_gate_denominator w x (t.cut:ℝ) hw hW hx).1)
    (fun t _=>(hold_gate_denominator w x (t.cut:ℝ) hw hW hx).2)
  have hR := rounded_original_second_local m e D P J (fChord p w x) j0 q p.box.ql p.box.qr (markEll w x) (markLeak w x)
    ⟨hm.1,by linarith [hm.2]⟩ he.1 BF hF PN Aff hquad qL Lq Rq el lk
  have hL := hDual.trans hR
  have hBE : (0:ℝ)<(BE:ℝ) := by norm_num [BE,sigma,gamma,a]
  apply (lt_div_iff₀ hBE).1
  obtain ⟨i,hi⟩ : ∃ i,0<w i := by
    by_contra! H
    have T : (∑ i,w i)≤0 := sum_nonpos (fun i _=>H i)
    linarith only [T,hW]
  have H : M<WAvg w (fun i=>realPlane p (x i)) := by
    unfold WAvg
    calc
      M = ∑ i,w i*M := by rw [←sum_mul,hW,one_mul]
      _ < _ := sum_lt_sum (fun i _=>mul_le_mul_of_nonneg_left (hMargin p hPck (x i) (hx i)).le (hw i))
        ⟨i,mem_univ i,mul_lt_mul_of_pos_left (hMargin p hPck (x i) (hx i)) hi⟩
  exact H.trans_le hL
#print axioms actual_low_exterior_payment_of_margin

theorem actual_low_exterior_payment_on_two_extreme_bands {I : Type*} [Fintype I] (w x : I→ℝ) (P M : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (hP : ∀ t : ℝ,(gAbove w x t)^2+(gBelow w x t)^2/(1-aAbove w x t)≤P)
    (hs : ∀ i, x i≤0.01 ∨ 0.89≤x i)
    (hMargin : ∀ p∈officialPackedRows,∀ y∈Icc (0:ℝ) 1,M<realPlane p y) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    M*(BE:ℝ)<
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*P-
      (9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_low_exterior_payment_of_margin w x P M hw hW hx hm he hP
    (fun i j=>actual_affine_on_two_extreme_bands (x i) (x j) (hx i) (hx j) (hs i) (hs j)) hMargin
#print axioms actual_low_exterior_payment_on_two_extreme_bands
end FranklV22YZActualSecondPlane
