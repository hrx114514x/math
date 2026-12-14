import Suite.PrattResumeIteratesDyadicBV
import Suite.PrattResumeIteratesSeedSieveGlobal
import Suite.PrattResumeIteratesSeedSieveScale
import Suite.PrattResumeIteratesEarlyPrimeUpperExact

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Genuine q-factor residue row after excluding small actual
multipliers. No BV or external Brun–Titchmarsh is needed. -/
theorem pratt_early_prime_residue_large_multiplier_row :
    ∃ C Y₀ : ℝ,0<C ∧ 1<Y₀ ∧ ∀ (M q : ℕ) (Y : ℝ),Y₀≤Y →
      q.Prime → ∀ A⊆prattSeedPrimeDyad M,
      (∀ p∈A,q∈(p-1).primeFactors ∧ Y<(((p-1)/q:ℕ):ℝ)) →
      (A.card:ℝ)≤C*(M:ℝ)/((q:ℝ)*Real.log Y) := by
  obtain ⟨K,hK,M₀,hRows⟩ := pratt_seed_one_class_global 1952 le_rfl
  let L := Real.log 2
  let Y₀ := max 16 (4*((M₀:ℝ)+1))
  have hL : 0<L := Real.log_pos (by norm_num)
  have hY₀ : 1<Y₀ := (by norm_num : (1:ℝ)<16).trans_le (le_max_left _ _)
  refine ⟨8*K,Y₀,by positivity,hY₀,?_⟩
  intro M q Y hY hq A hA hGood
  let m (p : ℕ) := (p-1)/q
  let B := A.image m
  let X := 2*(M:ℝ)/(q:ℝ)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hY1 := hY₀.trans_le hY
  have hYL := Real.log_pos hY1
  have hY16 : 16≤Y := (le_max_left _ _).trans hY
  have hMrec (p : ℕ) (hp : p∈A) : q*m p+1=p := by
    have hp0 : 1≤p := (Finset.mem_filter.mp (hA hp)).2.one_lt.le
    unfold m
    rw [Nat.mul_comm q, Nat.div_mul_cancel (Nat.mem_primeFactors.mp (hGood p hp).1).2.1, Nat.sub_add_cancel hp0]
  have hB (z : ℕ) (hz : z∈B) : Y<(z:ℝ) ∧ (z:ℝ)≤X ∧ (q*z+1).Prime := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hs := hA hp
    have hP := (Finset.mem_filter.mp hs).2
    have hU := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
    refine ⟨(hGood p hp).2,?_,by rw [hMrec p hp]; exact hP⟩
    apply (le_div_iff₀ hq0).mpr
    have H : m p*q≤2*M := by
      have H₁ := hMrec p hp
      rw [mul_comm q] at H₁
      omega
    exact_mod_cast H
  have hCard : (A.card:ℝ)=(B.card:ℝ) := by
    have hInj : Set.InjOn m (↑A:Set ℕ) := by
      intro p hp p' hp' he
      calc
        p = q*m p+1 := (hMrec p hp).symm
        _ = q*m p'+1 := by rw [he]
        _ = p' := hMrec p' hp'
    rw [Finset.card_image_of_injOn hInj]
  rw [hCard]
  by_cases hXY : Y≤X
  · obtain ⟨a,b,ha,hab,hYlo,hXu,hXhi,hLa,_⟩ :=
      pratt_seed_sieve_real_scale_cover Y X ((by norm_num : (4:ℝ)≤16).trans hY16) hXY
    have hLa' : Real.log Y/2≤(a:ℝ)*L := by
      have H : 4*L=Real.log 16 := by
        rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
        dsimp only [L]
        norm_num
      have HH := Real.log_le_log (by norm_num : (0:ℝ)<16) hY16
      rw [←H] at HH
      change Real.log Y-2*L≤(a:ℝ)*L at hLa
      linarith only [HH,hLa]
    have hM : M₀≤2^a := by
      have hLog : Real.log ((M₀:ℝ)+1)≤(a:ℝ)*L := by
        have H := (le_max_right (16:ℝ) (4*((M₀:ℝ)+1))).trans hY
        have hmPos : 0<(M₀:ℝ)+1 := by positivity
        have H' := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<4) hmPos) H
        rw [Real.log_mul (by norm_num) hmPos.ne',show Real.log 4=2*L by
          rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]; norm_num [L]] at H'
        change Real.log Y-2*L≤(a:ℝ)*L at hLa
        linarith only [hLa,H']
      have hCast : ((2^a:ℕ):ℝ)=Real.exp ((a:ℝ)*L) := by
        push_cast
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      have hFin := Real.exp_le_exp.mpr hLog
      rw [Real.exp_log (by positivity : 0<(M₀:ℝ)+1),←hCast] at hFin
      exact_mod_cast (show (M₀:ℝ)≤((2^a:ℕ):ℝ) by linarith)
    have hLocal (z : ℕ) (hz : z∈B) : 2^a<z ∧ z≤2^(b+1) ∧ (q*z+1).Prime :=
      ⟨by exact_mod_cast hYlo.trans (hB z hz).1,by exact_mod_cast (hB z hz).2.1.trans hXu,(hB z hz).2.2⟩
    have hRec := (hRows q a b B hq.pos ha hab hM hLocal (by
      intro i hi p hp hd
      have hp' := (Finset.mem_filter.mp hp).2
      exact (Nat.dvd_prime hq).mp hd |>.resolve_left hp'.ne_one)).1
    calc
      _ ≤ (K/((a:ℝ)*L))*((2^(b+1):ℕ):ℝ) := hRec
      _ ≤ (K/(Real.log Y/2))*(2*X) :=
        mul_le_mul (div_le_div_of_nonneg_left hK.le (by positivity) hLa') hXhi (by positivity) (by positivity)
      _ = _ := by dsimp only [X]; ring
  · have hEmpty : B=∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun z hz=> hXY ((hB z hz).1.le.trans (hB z hz).2.1))
    rw [hEmpty,Finset.card_empty,Nat.cast_zero]
    positivity

#print axioms pratt_early_prime_residue_large_multiplier_row
end
end Pratt
