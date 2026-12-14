import Suite.PrattResumeLabelAbsentAffineResidues
import Suite.PrattResumeLabelUnmarkedBaseDensity
import Suite.PrattResumeLabelModelTotientNormalization

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelPairResidues (b p : ℕ) : Finset (ZMod p) :=
  prattLabelAbsentAndAffineResidues b p True True

theorem pratt_label_pair_residue_dim (b p : ℕ) : (prattLabelPairResidues b p).card≤2 := by
  unfold prattLabelPairResidues prattLabelAbsentAndAffineResidues
  refine (Finset.card_union_le _ _).trans ?_
  split <;> split <;> simp

theorem pratt_label_pair_euler_density (z : ℝ) (b : ℕ) (hz : 2≤z) (hb : 0<b) :
    (∏ p∈(cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p),
        (1-((prattLabelPairResidues b p).card:ℝ)/(p:ℝ)))≤
      (8/Real.log z)^2*((b:ℝ)/(b.totient:ℝ)) := by
  let P := (cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p)
  let f (p : ℕ) := 1-1/(p:ℝ)
  let g (p : ℕ) : ℝ := if p∣b then (p:ℝ)/((p:ℝ)-1) else 1
  have hPr (p : ℕ) (hp : p∈P) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hP2 (p : ℕ) (hp : p∈P) : (2:ℝ)≤p := by exact_mod_cast (hPr p hp).two_le
  have hF (p : ℕ) (hp : p∈P) : 0≤f p := by
    unfold f
    exact sub_nonneg.mpr ((div_le_one (by linarith only [hP2 p hp])).mpr
      (by linarith only [hP2 p hp]))
  have hD (p : ℕ) (hp : p∈P) : 0≤1-((prattLabelPairResidues b p).card:ℝ)/(p:ℝ) := by
    exact sub_nonneg.mpr ((div_le_one (by linarith only [hP2 p hp])).mpr
      ((by exact_mod_cast pratt_label_pair_residue_dim b p :
        ((prattLabelPairResidues b p).card:ℝ)≤2).trans (hP2 p hp)))
  have hLocal (p : ℕ) (hp : p∈P) : 1-((prattLabelPairResidues b p).card:ℝ)/(p:ℝ)≤f p^2*g p := by
    rw [prattLabelPairResidues,pratt_label_absent_and_affine_card b p (hPr p hp)]
    have h0 : (p:ℝ)≠0 := by linarith only [hP2 p hp]
    have h1 : (p:ℝ)-1≠0 := by linarith only [hP2 p hp]
    by_cases h : p∣b
    · simp only [if_true, true_and, h, not_true_eq_false, if_false, add_zero, Nat.cast_one,f,g]
      exact (show 1-1/(p:ℝ)=(1-1/(p:ℝ))^2*((p:ℝ)/((p:ℝ)-1)) by
        field_simp [h0,h1] <;> ring).le
    · simp only [if_true,true_and,h,not_false_eq_true,if_false,show (1+1:ℕ)=2 by norm_num,Nat.cast_ofNat,mul_one,f,g]
      rw [show (2:ℝ)/(p:ℝ)=2*(1/(p:ℝ)) by ring]
      nlinarith only [sq_nonneg (1/(p:ℝ))]
  have hBase : (∏ p∈P,f p)≤8/Real.log z := by
    have HR := pratt_label_unmarked_prime_base z 1 hz (by norm_num) (by simp)
    unfold prattLabelPrimeBaseDensity at HR
    have HF : ((cutoffPrimes ⌊z⌋₊).filter (fun p=>3≤p ∧ ¬p∣1))=P := by
      ext p
      by_cases hp : p∈cutoffPrimes ⌊z⌋₊
      · have hp' := (Finset.mem_filter.mp hp).2
        have hp1 : ¬p∣1 := fun H=>hp'.ne_one (Nat.dvd_one.mp H)
        simp only [P,Finset.mem_filter,hp,true_and,hp1,not_false_eq_true,and_true]
      · simp [P,hp]
    rwa [HF] at HR
  have hFactor : (∏ p∈P,g p)≤(b:ℝ)/(b.totient:ℝ) := by
    unfold g
    rw [←Finset.prod_filter,←pratt_label_model_weight_eq_totient_ratio b hb,prattLabelModelWeight]
    let A := P.filter (fun p=>p∣b)
    let B := b.primeFactors
    let w (p : ℕ) := (p:ℝ)/((p:ℝ)-1)
    have hAB : A⊆B := by
      intro p hp
      obtain ⟨hpP,hpd⟩:=Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hPr p hpP,hpd,hb.ne'⟩
    have hW (p : ℕ) (hp : p∈B) : 1≤w p := by
      have h₂ : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact (le_div_iff₀ (by linarith only [h₂])).mpr (by linarith)
    have H : (1:ℝ)≤∏ p∈B\A,w p := by
      simpa using Finset.prod_le_prod (s:=B\A) (f:=fun _=>(1:ℝ))
        (fun _ _=>zero_le_one) (fun p hp=>hW p (Finset.mem_sdiff.mp hp).1)
    change (∏ p∈A,w p)≤∏ p∈B,w p
    rw [←Finset.prod_sdiff hAB]
    exact le_mul_of_one_le_left (Finset.prod_nonneg (fun p hp=>zero_le_one.trans (hW p (hAB hp)))) H
  have hF0 : 0≤∏ p∈P,f p := Finset.prod_nonneg hF
  have hT0 : 0≤(b:ℝ)/(b.totient:ℝ) := by positivity
  have hG0 : 0≤∏ p∈P,g p := Finset.prod_nonneg (fun p hp=>by
    have H := hP2 p hp
    unfold g
    split
    · exact div_nonneg (by positivity) (by linarith)
    · norm_num)
  calc
    _ ≤ ∏ p∈P,f p^2*g p := Finset.prod_le_prod hD hLocal
    _ = (∏ p∈P,f p)^2*(∏ p∈P,g p) := by rw [Finset.prod_mul_distrib,Finset.prod_pow]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hF0 hBase _) hFactor hG0 (sq_nonneg _)

#print axioms pratt_label_pair_euler_density
end
end Pratt
