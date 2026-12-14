import Suite.PrattV40QuantitativeFixedLongUniformPower
import Suite.PrattV40QuantitativeFixedLongHeightWordTwo

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

def sourcePrimeHeightExceptional (M : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range (M+1)).filter (fun p=>p.Prime ∧ a*Real.log (p:ℝ)≤Pratt.height p)

theorem source_prime_height_power_saving (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ᶠ M : ℕ in atTop,
      ((sourcePrimeHeightExceptional M a).card:ℝ)≤C*(M:ℝ)^(1-δ) := by
  obtain ⟨δ₀,C,hδ,hC,H⟩:=source_shift_uniform_long_power (a/2) (by positivity)
  let δ := min δ₀ (1/2)
  have hδ0 : 0<δ := lt_min hδ (by norm_num)
  refine ⟨δ,C+2,hδ0,by linarith,?_⟩
  have HH := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H
  filter_upwards [HH,eventually_ge_atTop (1:ℕ)] with M hM hM1
  let F := sourcePrimeHeightExceptional M a
  let A := F.filter (fun p=>p^2≤M)
  let B := F.filter (fun p=>¬p^2≤M)
  have hA : A⊆Finset.range (⌊Real.sqrt M⌋₊+1) := by
    intro p hp
    have hP := (Finset.mem_filter.mp hp).2
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have he : (p:ℝ)^2≤M := by exact_mod_cast hP
    exact Real.le_sqrt_of_sq_le he
  have hM' : (1:ℝ)≤M := by exact_mod_cast hM1
  have hM0 : 0<(M:ℝ) := by linarith
  have hA' : (A.card:ℝ)≤2*(M:ℝ)^(1/2:ℝ) := by
    have hC := Finset.card_le_card hA
    rw [Finset.card_range] at hC
    have H : (A.card:ℝ)≤(⌊Real.sqrt M⌋₊:ℕ)+1 := by exact_mod_cast hC
    have H' := Nat.floor_le (Real.sqrt_nonneg (M:ℝ))
    have h₁ := Real.one_le_sqrt.mpr hM'
    rw [←Real.sqrt_eq_rpow]
    linarith
  have hp (p : B) : p.val.Prime ∧ a*Real.log (p.val:ℝ)≤Pratt.height p.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
  have Hword (p : B) := source_height_word_from_two p.val (hp p).1
  let f (p : B) : List ℕ := (Hword p).choose
  have hf (p : B) := (Hword p).choose_spec
  let Z : Finset (List ℕ) := Finset.univ.image f
  have hI : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact (hf p).2.1.symm.trans ((congrArg (Pratt.readPrimePath 2) h).trans (hf q).2.1)
  have hCard : Z.card=B.card := by
    dsimp [Z]
    rw [Finset.card_image_of_injective _ hI]
    simp
  have hZ (w : List ℕ) (hw : w∈Z) : (∀ m∈w,0<m) ∧
      (∀ i≤w.length,(Pratt.readPrimePath 2 (w.take i)).Prime) ∧
      (Pratt.readPrimePath 2 w:ℝ)≤2*M ∧ (a/2)*Real.log M≤w.length := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hW,hEnd,hLen⟩:=hf p
    have hB := Finset.mem_filter.mp p.property
    have hP := Finset.mem_filter.mp hB.1
    have hpM := Nat.le_of_lt_succ (Finset.mem_range.mp hP.1)
    have hp0 : (0:ℝ)<p.val := by exact_mod_cast (hp p).1.pos
    have hpL : Real.log M≤2*Real.log (p.val:ℝ) := by
      have hL := Real.log_le_log hM0 (show (M:ℝ)≤(p.val:ℝ)^2 by exact_mod_cast le_of_lt (lt_of_not_ge hB.2))
      rwa [Real.log_pow] at hL
    refine ⟨hW.1,fun i hi=>(hW.2 i hi).2,?_,?_⟩
    · rw [hEnd]
      exact (show (p.val:ℝ)≤M by exact_mod_cast hpM).trans (by linarith)
    · rw [hLen]
      have H := mul_le_mul_of_nonneg_left hpL (show 0≤a/2 by positivity)
      linarith [(hp p).2]
  have hB' : (B.card:ℝ)≤C*(M:ℝ)^(1-δ₀) := by
    rw [←hCard]
    exact hM 2 Nat.prime_two Z hZ
  have hTot : A.card+B.card=F.card := by
    simpa only [A,B,Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_filter_add_sum_filter_not F (fun p=>p^2≤M) (fun _=>(1:ℕ)))
  change (F.card:ℝ)≤_
  have hPowA : (M:ℝ)^(1/2:ℝ)≤(M:ℝ)^(1-δ) :=
    Real.rpow_le_rpow_of_exponent_le hM' (by linarith [min_le_right δ₀ (1/2:ℝ)])
  have hPowB : (M:ℝ)^(1-δ₀)≤(M:ℝ)^(1-δ) :=
    Real.rpow_le_rpow_of_exponent_le hM' (by linarith [min_le_left δ₀ (1/2:ℝ)])
  have hTot' : (A.card:ℝ)+(B.card:ℝ)=F.card := by exact_mod_cast hTot
  rw [←hTot']
  linarith [hA'.trans (mul_le_mul_of_nonneg_left hPowA (by norm_num)),
    hB'.trans (mul_le_mul_of_nonneg_left hPowB hC.le)]

#print axioms source_prime_height_power_saving
end
end QuantitativePratt
