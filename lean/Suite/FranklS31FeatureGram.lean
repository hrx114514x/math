import Suite.FranklV22ShiftTwoPointMin
import Suite.FranklV22YZExteriorGram

namespace FranklS31FeatureGram
open Finset Set
open FranklV22ShiftExtremeSupport FranklV22ShiftTwoPointMin FranklV22ShiftExtremeMin
open FranklV22ShiftMomentConcavity

noncomputable section
def reciprocalPoly (N ξ t : ℝ) : ℝ := t^2/N+ξ*t

/-- The full exterior correction, including its linear term and the
endpoint cap, is nonpositive throughout the closed feature tile. -/
theorem feature_tile_reciprocal_correction_nonpos
    {N ξ ψ fc fl fh : ℝ} (hN : 0 < N) (hl : fl ≤ fc) (hh : fc ≤ fh) :
    reciprocalPoly N ξ (ψ-fc) -
      max (reciprocalPoly N ξ (ψ-fl)) (reciprocalPoly N ξ (ψ-fh)) ≤ 0 := by
  by_cases h : fl=fh
  · have : fc=fl := le_antisymm (hh.trans_eq h.symm) hl
    simp [this,h]
  · have a : 0 < fh-fl := sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) h)
    let w := (fh-fc)/(fh-fl)
    let z := (fc-fl)/(fh-fl)
    have hw : 0≤w := div_nonneg (sub_nonneg.mpr hh) a.le
    have hz : 0≤z := div_nonneg (sub_nonneg.mpr hl) a.le
    have hs : w+z=1 := by
      dsimp [w,z]
      rw [←add_div]
      rw [show fh-fc+(fc-fl)=fh-fl by ring,div_self a.ne']
    have he : w*(ψ-fl)+z*(ψ-fh)=ψ-fc := by
      dsimp [w,z]
      field_simp [a.ne']
      <;> ring
    have sq := moment_square_convex (u:=ψ-fl) (v:=ψ-fh) hw hz hs
    rw [he] at sq
    have hdiv := div_le_div_of_nonneg_right sq hN.le
    have hlin : reciprocalPoly N ξ (ψ-fc) ≤
        w*reciprocalPoly N ξ (ψ-fl)+z*reciprocalPoly N ξ (ψ-fh) := by
      unfold reciprocalPoly
      rw [add_div] at hdiv
      have hx : (w*(ψ-fl)^2)/N = w*((ψ-fl)^2/N) := by ring
      have hy : (z*(ψ-fh)^2)/N = z*((ψ-fh)^2/N) := by ring
      rw [hx,hy] at hdiv
      calc
        _ ≤ (w*((ψ-fl)^2/N)+z*((ψ-fh)^2/N))+ξ*(ψ-fc) := add_le_add_right hdiv _
        _ = _ := by rw [←he]; ring
    have hu := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left (reciprocalPoly N ξ (ψ-fl)) (reciprocalPoly N ξ (ψ-fh))) hw)
      (mul_le_mul_of_nonneg_left (le_max_right (reciprocalPoly N ξ (ψ-fl)) (reciprocalPoly N ξ (ψ-fh))) hz)
    rw [←add_mul,hs,one_mul] at hu
    exact sub_nonpos.mpr (hlin.trans hu)

/-- A literal reciprocal rank-one square is paid from a real negative
moment Gram, with its dual square-norm shown explicitly. -/
theorem negative_moment_gram_pays_reciprocal
    {ι : Type*} (S : Finset ι) (c u v : ι→ℝ) (N : ℝ)
    (hc : ∀ i∈S,0≤c i) (hN : 0<N)
    (norm : ∑ i∈S,c i*u i^2 ≤ N) :
    (∑ i∈S,c i*u i*v i)^2/N ≤ ∑ i∈S,c i*v i^2 := by
  let f := fun i => Real.sqrt (c i)*u i
  let g := fun i => Real.sqrt (c i)*v i
  have hp : ∑ i∈S,f i*g i = ∑ i∈S,c i*u i*v i := by
    apply sum_congr rfl
    intro i hi
    dsimp [f,g]
    rw [show Real.sqrt (c i)*u i*(Real.sqrt (c i)*v i) =
      (Real.sqrt (c i))^2*u i*v i by ring,Real.sq_sqrt (hc i hi)]
  have hsq (a : ι→ℝ) : ∑ i∈S,(Real.sqrt (c i)*a i)^2 = ∑ i∈S,c i*a i^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hc i hi)]
  have H := sum_mul_sq_le_sq_mul_sq S f g
  rw [hp] at H
  dsimp only [f,g] at H
  rw [hsq,hsq] at H
  exact (div_le_iff₀ hN).mpr (H.trans (by
    exact (mul_le_mul_of_nonneg_right norm
      (sum_nonneg fun i hi=>mul_nonneg (hc i hi) (sq_nonneg (v i)))).trans_eq (mul_comm _ _)))

/-- Concavity after absorption of the rank-one correction, before
taking any support reduction. All input features retain their labels. -/
theorem moment_gram_reciprocal_concave {J ι : Type*} [Fintype J] [DecidableEq J]
    (S : Finset ι) (c u : ι→ℝ) (V : ι→J→ℝ) (x L : J→ℝ) (m N ξ ψ cap : ℝ)
    (hc : ∀ i∈S,0≤c i) (hN : 0<N) (norm : ∑ i∈S,c i*u i^2≤N) :
    let M := fun (i : ι) (p : J→ℝ) => linearWeighted (V i) p
    let F := fun p => linearWeighted L p-(∑ i∈S,c i*(M i p)^2)+
      reciprocalPoly N ξ (ψ-∑ i∈S,c i*u i*M i p)-cap
    ConcaveOn ℝ (meanSimplex x m) F := by
  dsimp only
  refine ⟨convex_meanSimplex x m,?_⟩
  intro p hp q hq a b ha hb hab
  change 0≤a at ha
  change 0≤b at hb
  let A := fun i=>linearWeighted (V i) p
  let B := fun i=>linearWeighted (V i) q
  let φ := fun M : ι→ℝ=> ∑ i∈S,c i*u i*M i
  let G := fun M : ι→ℝ=> ∑ i∈S,c i*(M i)^2
  have hL := linearWeighted_blend L p q a b
  have hφ : φ (fun i=>a*A i+b*B i)=a*φ A+b*φ B := by
    unfold φ
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i _=>by ring)
  have hδ : φ (fun i=>A i-B i)=φ A-φ B := by
    unfold φ
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun i _=>by ring)
  have hG : a*G A+b*G B-G (fun i=>a*A i+b*B i) =
      a*b*G (fun i=>A i-B i) := by
    unfold G
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination -(c i*(a*(A i)^2+b*(B i)^2))*hab
  have hP : a*reciprocalPoly N ξ (ψ-φ A)+b*reciprocalPoly N ξ (ψ-φ B)-
      reciprocalPoly N ξ (ψ-(a*φ A+b*φ B)) =
      a*b*((φ A-φ B)^2/N) := by
    have h₁ : ψ-(a*φ A+b*φ B)=a*(ψ-φ A)+b*(ψ-φ B) := by
      linear_combination -ψ*hab
    rw [h₁]
    have h₂ (p q : ℝ) : a*p^2+b*q^2-(a*p+b*q)^2=a*b*(p-q)^2 := by
      linear_combination -(a*p^2+b*q^2)*hab
    have h₃ : (ψ-φ A)-(ψ-φ B)=-(φ A-φ B) := by ring
    unfold reciprocalPoly
    linear_combination (h₂ (ψ-φ A) (ψ-φ B))/N + a*b/N*congrArg (fun t : ℝ=>t^2) h₃
  have hPay : (φ A-φ B)^2/N≤G (fun i=>A i-B i) := by
    rw [←hδ]
    exact negative_moment_gram_pays_reciprocal S c u (fun i=>A i-B i) N hc hN norm
  have hnon := mul_le_mul_of_nonneg_left hPay (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  change a*(linearWeighted L p-G A+reciprocalPoly N ξ (ψ-φ A)-cap)+
      b*(linearWeighted L q-G B+reciprocalPoly N ξ (ψ-φ B)-cap) ≤
    linearWeighted L (blend a b p q)-G (fun i=>linearWeighted (V i) (blend a b p q))+
      reciprocalPoly N ξ (ψ-φ (fun i=>linearWeighted (V i) (blend a b p q)))-cap
  simp only [linearWeighted_blend]
  change _ ≤ a*linearWeighted L p+b*linearWeighted L q-G (fun i=>a*A i+b*B i)+
    reciprocalPoly N ξ (ψ-φ (fun i=>a*A i+b*B i))-cap
  rw [hφ]
  linarith only [hG,hP,hnon,congrArg (fun t : ℝ=>t*cap) hab]

/-- Finite weights on the unchanged input labels. With the actual moment
held fixed, a concave continuous objective has a two-label minimum. -/
theorem exists_two_original_labels {J : Type*} [Fintype J] [DecidableEq J]
    (x : J→ℝ) (m : ℝ) (p : J→ℝ) (F : (J→ℝ)→ℝ)
    (hp : p∈meanSimplex x m) (hC : Continuous F)
    (hconc : ConcaveOn ℝ (meanSimplex x m) F) :
    ∃ q∈meanSimplex x m, ((univ.filter (fun i=>0<q i)).card≤2) ∧ F q≤F p := by
  obtain ⟨q,hq,hmin⟩ := exists_extreme_min (compact_meanSimplex x m) ⟨p,hp⟩ hC hconc
  refine ⟨q,extremePoints_subset hq,?_,hmin p hp⟩
  by_contra H
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp (lt_of_not_ge H)
  exact extreme_no_three x q m hq hij hik hjk (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2

/-- Exact rational decimal for the B.5 S31 high stripe. -/
def s31HighN : ℝ := 15095317 / 1000000000

theorem s31_high_correction_nonpos {ξ ψ fc fl fh : ℝ}
    (hl : fl≤fc) (hh : fc≤fh) :
    (ψ-fc)^2/s31HighN+ξ*(ψ-fc) -
      max ((ψ-fl)^2/s31HighN+ξ*(ψ-fl)) ((ψ-fh)^2/s31HighN+ξ*(ψ-fh)) ≤ 0 := by
  exact feature_tile_reciprocal_correction_nonpos (N:=s31HighN)
    (by norm_num [s31HighN]) hl hh

/-- Finite feature-labelled S31 form: the one rank-one payment is not
assumed concave, but is absorbed into the signed moment Gram. -/
theorem s31_high_finite_gram_reduces_to_two_labels
    {J ι : Type*} [Fintype J] [DecidableEq J]
    (S : Finset ι) (c u : ι→ℝ) (V : ι→J→ℝ) (x L p : J→ℝ) (m ξ ψ fl fh : ℝ)
    (hp : p∈meanSimplex x m)
    (coeff_nonnegative : ∀ i∈S,0≤c i)
    (reciprocal_norm_bound : ∑ i∈S,c i*u i^2 ≤ s31HighN) :
    let M := fun (i : ι) (p : J→ℝ) => linearWeighted (V i) p
    let F := fun p => linearWeighted L p-(∑ i∈S,c i*(M i p)^2)+
      reciprocalPoly s31HighN ξ (ψ-∑ i∈S,c i*u i*M i p) -
      max (reciprocalPoly s31HighN ξ (ψ-fl)) (reciprocalPoly s31HighN ξ (ψ-fh))
    ∃ q∈meanSimplex x m, ((univ.filter (fun i=>0<q i)).card≤2) ∧ F q≤F p := by
  dsimp only
  apply exists_two_original_labels x m p _ hp
  · unfold linearWeighted reciprocalPoly
    fun_prop
  · exact moment_gram_reciprocal_concave S c u V x L m s31HighN ξ ψ _
      coeff_nonnegative (by norm_num [s31HighN]) reciprocal_norm_bound

end
end FranklS31FeatureGram
#print axioms FranklS31FeatureGram.feature_tile_reciprocal_correction_nonpos
#print axioms FranklS31FeatureGram.negative_moment_gram_pays_reciprocal
#print axioms FranklS31FeatureGram.moment_gram_reciprocal_concave
#print axioms FranklS31FeatureGram.exists_two_original_labels

#print axioms FranklS31FeatureGram.s31_high_correction_nonpos
#print axioms FranklS31FeatureGram.s31_high_finite_gram_reduces_to_two_labels
