import Suite.PrattResumeLabelPairSource
import Suite.PrattResumeLabelPairWindow
import Suite.PrattResumeLabelLargeTransport
import Mathlib.Data.Nat.Totient
import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelLargeScale
import Suite.PrattResumeTotientHarmonic

import Suite.PrattResumeLabelOffdiagAffineRow
import Suite.PrattResumeLabelOffdiagBoundaryGeometry
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

/-- Genuine boundary off-diagonal for actual large products qr and
source primes p.  The only remaining coefficient is the signed outer
norm, matching the source's q-sum. -/
theorem pratt_label_actual_offdiag_boundary_raw :
    ∃ K : ℝ,0<K ∧ ∀ (X : ℕ),0<X →
      let U := Real.log (X:ℝ)
      256≤U → 2*U^2≤Real.exp (U/3) →
      ∀ (V : Finset (ℕ×ℕ×ℕ)) (g : ℕ→ℝ) (c : ℝ),
        (∀ q,q.Prime→|g q|≤1) → |c|≤8 →
        (∀ z∈V,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.1.Prime ∧ z.2.2.Prime ∧
          z.2.1≤z.2.2 ∧ z.2.2≤2*X ∧ z.2.1*z.2.2∣z.1-1 ∧
          z.2.1*z.2.2∉prattLabelSourceCutoff X) →
        (∑ z∈V,2*|prattLabelCentered g c z.2.1*prattLabelCentered g c z.2.2|)≤
          K*(X:ℝ)/Real.sqrt U*
            ∑ q∈(Finset.Icc 1 (2*X)).filter Nat.Prime,|prattLabelCentered g c q|/((q:ℝ)-1) := by
  obtain ⟨A,hA,HA⟩:=pratt_label_offdiag_affine_row
  let C := 2/Real.log 2+8
  have hC : 0<C := by unfold C; positivity
  refine ⟨8*C*A*Real.exp 1,by positivity,?_⟩
  intro X hX
  dsimp only
  intro hU hExp V g c hg hc hV
  let U := Real.log (X:ℝ)
  let S := Real.sqrt U
  let Y := prattLabelCentered g c
  let Q := (Finset.Icc 1 (2*X)).filter Nat.Prime
  let M := Finset.Icc 1 (prattLabelLargeMultiplierCut X)
  let I := Q×ˢM
  let F (z : ℕ×ℕ×ℕ) : ℕ×ℕ := (z.2.1,(z.1-1)/(z.2.1*z.2.2))
  let w (z : ℕ×ℕ×ℕ) := 2*|Y z.2.1*Y z.2.2|
  have hX₀ : (0:ℝ)<X := by exact_mod_cast hX
  have hU₀ : 0<U := by unfold U; linarith
  have hS₀ : 0<S := Real.sqrt_pos.mpr hU₀
  have hS₂ : 2≤S := (Real.le_sqrt (by norm_num) hU₀.le).mpr (by norm_num; linarith)
  obtain ⟨_,hMp,_,hMl,_,_⟩:=pratt_label_large_multiplier_scale X hU
  have hGeom (z : ℕ×ℕ×ℕ) (hz : z∈V) :
      0<(F z).2 ∧ (F z).2≤prattLabelLargeMultiplierCut X ∧
        (((F z).2*z.2.1:ℕ):ℝ)≤2*Real.exp (2*U/3) := by
    obtain ⟨hp,hpL,hpU,hq,hr,hqr,hrU,hDiv,hCut⟩:=hV z hz
    apply pratt_label_offdiag_boundary_geometry X z.1 z.2.1 z.2.2 (F z).2 hX hp hpU hq hr hqr
    · unfold F
      rw [Nat.div_mul_cancel hDiv,Nat.sub_add_cancel hp.one_lt.le]
    · exact hCut
    · linarith
  have hMap (z : ℕ×ℕ×ℕ) (hz : z∈V) : F z∈I := by
    obtain ⟨hp,hpL,hpU,hq,hr,hqr,hrU,hDiv,hCut⟩:=hV z hz
    have HH := hGeom z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq.pos,hqr.trans hrU⟩,hq⟩,Finset.mem_Icc.mpr ⟨HH.1,HH.2.1⟩⟩
  have hL : Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hX₀.ne']
    change Real.log 2+U≤2*U
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hRow (a : ℕ×ℕ) (ha : a∈I) :
      (∑ z∈V.filter (fun z=>F z=a),w z) ≤
        (4*C*A*(X:ℝ)/U)*(|Y a.1|/((a.1:ℝ)-1))*(1/(a.2.totient:ℝ)) := by
    let T := V.filter (fun z=>F z=a)
    obtain ⟨haQ,haM⟩:=Finset.mem_product.mp ha
    have hqP : a.1.Prime := (Finset.mem_filter.mp haQ).2
    have hq₀ : 0<a.1 := hqP.pos
    have hqR : (0:ℝ)<(a.1:ℝ)-1 := by
      have H : (2:ℝ)≤a.1 := by exact_mod_cast hqP.two_le
      linarith
    have hm : 0<a.2 := (Finset.mem_Icc.mp haM).1
    have hmT : (0:ℝ)<a.2.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    by_cases hT : T.Nonempty
    · obtain ⟨z,hz⟩:=hT
      obtain ⟨hzV,hza⟩:=Finset.mem_filter.mp hz
      have HB := (hGeom z hzV).2.2
      have hQEq : z.2.1=a.1 := by simpa only [F] using congrArg Prod.fst hza
      rw [hza,hQEq] at HB
      let b := a.2*a.1
      have hb : 0<b := Nat.mul_pos hm hq₀
      let W := prattLabelAffinePairWindow X b
      have hRev (z : ℕ×ℕ×ℕ) (hz : z∈T) : b*z.2.2+1=z.1 := by
        obtain ⟨hzV,hza⟩:=Finset.mem_filter.mp hz
        have H := hV z hzV
        have hQEq : z.2.1=a.1 := by simpa only [F] using congrArg Prod.fst hza
        have hMEq : (z.1-1)/(z.2.1*z.2.2)=a.2 := congrArg (fun a : ℕ×ℕ=>a.2) hza
        unfold b
        rw [←hQEq,←hMEq,mul_assoc,Nat.div_mul_cancel H.2.2.2.2.2.2.2.1,
          Nat.sub_add_cancel H.1.one_lt.le]
      have hImg : (T.image (fun z=>z.2.2))⊆W := by
        intro r hr
        obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hr
        have H := hV z (Finset.mem_filter.mp hz).1
        have E := hRev z hz
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨H.2.2.2.2.1.pos,H.2.2.2.2.2.2.1⟩,
          H.2.2.2.2.1,?_,?_,?_⟩
        · simpa only [E] using H.1
        · simpa only [E] using H.2.1
        · simpa only [E] using H.2.2.1
      have hInj : Set.InjOn (fun z : ℕ×ℕ×ℕ=>z.2.2) (↑T : Set (ℕ×ℕ×ℕ)) := by
        intro z hz z' hz' HE
        have HH : F z = F z' := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm
        have Hq : z.2.1=z'.2.1 := by simpa only [F] using congrArg Prod.fst HH
        refine Prod.ext ?_ (Prod.ext Hq HE)
        change z.2.2 = z'.2.2 at HE
        rw [←hRev z hz,←hRev z' hz',HE]
      have hCard : T.card≤W.card := (Finset.card_image_of_injOn hInj).symm.le.trans (Finset.card_le_card hImg)
      have hWeight (z : ℕ×ℕ×ℕ) (hz : z∈T) : w z≤4*C*U*|Y a.1| := by
        obtain ⟨hzV,hza⟩:=Finset.mem_filter.mp hz
        have H := hV z hzV
        have hqEq : z.2.1=a.1 := by simpa only [F] using congrArg Prod.fst hza
        have hrp := H.2.2.2.2.1
        have hrl := Real.log_le_log (by exact_mod_cast hrp.pos)
          (by exact_mod_cast H.2.2.2.2.2.2.1 : (z.2.2:ℝ)≤((2*X:ℕ):ℝ))
        have hY : |Y z.2.2|≤C*(2*U) := (pratt_label_centered_actual_pointwise g c hg hc _ hrp).trans
          (mul_le_mul_of_nonneg_left (hrl.trans hL) hC.le)
        unfold w
        rw [abs_mul,hqEq]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
          (by norm_num : 0≤(2:ℝ))).trans_eq (by ring)
      have hBnd : (W.card:ℝ)≤A*(X:ℝ)/U^2*(1/(b.totient:ℝ)) := HA X b hX hb
        (by linarith) HB hExp
      have hTot : (a.2.totient:ℝ)*((a.1:ℝ)-1)≤(b.totient:ℝ) := by
        have H := pratt_label_totient_prime_product_lower a.2 a.1 hqP
        rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub hqP.one_lt.le,←Nat.cast_mul]
        exact_mod_cast H
      have hTot' : 1/(b.totient:ℝ)≤1/((a.2.totient:ℝ)*((a.1:ℝ)-1)) :=
        one_div_le_one_div_of_le (mul_pos hmT hqR) hTot
      calc
        _ ≤ ∑ _z∈T,4*C*U*|Y a.1| := Finset.sum_le_sum hWeight
        _ = (T.card:ℝ)*(4*C*U*|Y a.1|) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ (A*(X:ℝ)/U^2*(1/(b.totient:ℝ)))*(4*C*U*|Y a.1|) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hCard).trans hBnd) (by positivity)
        _ ≤ (A*(X:ℝ)/U^2*(1/((a.2.totient:ℝ)*((a.1:ℝ)-1))))*(4*C*U*|Y a.1|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTot' (by positivity)) (by positivity)
        _ = _ := by field_simp [hU₀.ne',hmT.ne',hqR.ne'] <;> ring
    · rw [show V.filter (fun z=>F z=a)=∅ from Finset.not_nonempty_iff_eq_empty.mp hT,Finset.sum_empty]
      positivity
  change (∑ z∈V,w z)≤_
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  refine (Finset.sum_le_sum hRow).trans ?_
  rw [Finset.sum_product]
  have hMsum :
      (∑ m∈M,1/(m.totient:ℝ))≤2*Real.exp 1*S := by
    have H := pratt_totient_harmonic_upper (prattLabelLargeMultiplierCut X) hMp
    refine H.trans ?_
    change Real.exp 1*(1+Real.log (prattLabelLargeMultiplierCut X:ℝ))≤_
    have hh : 1+Real.log (prattLabelLargeMultiplierCut X:ℝ)≤2*S := by
      change Real.log (prattLabelLargeMultiplierCut X:ℝ)≤1+S at hMl
      linarith
    convert mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le using 1 <;> ring
  calc
    _ = (4*C*A*(X:ℝ)/U)*(∑ q∈Q,|Y q|/((q:ℝ)-1))*(∑ m∈M,1/(m.totient:ℝ)) := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm'
      rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ (4*C*A*(X:ℝ)/U)*(∑ q∈Q,|Y q|/((q:ℝ)-1))*(2*Real.exp 1*S) := by
      apply mul_le_mul_of_nonneg_left hMsum
      apply mul_nonneg (by positivity) (Finset.sum_nonneg (fun q hq=>by
        have hq₂ : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        exact div_nonneg (abs_nonneg _) (by linarith)))
    _ = _ := by
      have H := Real.sq_sqrt hU₀.le
      change S^2=U at H
      rw [←H]
      field_simp [hS₀.ne']
      <;> ring

#print axioms pratt_label_actual_offdiag_boundary_raw
end
end Pratt
