import Suite.FranklHeldOrientationBinomialTiltFourMoment

namespace FranklHeldOrientationBinomialTiltFour
open scoped BigOperators
open Real Set Finset
open FranklV22YZBernoulliFenchel
local notation "KBin" => FranklV22YZEarlyCountCurvature.KL
local notation "KL" => FranklV22YZEndpointGibbs.KL
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

theorem seed_probability (p : ℝ) : ∑ i,seedQ p i=1 := by
  rw [Fin.sum_univ_three]
  norm_num [seedQ,Fin.ext_iff]
  ring

theorem actual_binomial_KL_four (p : ℝ) (hp : p∈Ioo (0:ℝ) 1)
    (P : Fin 3→ℝ) (P0 : ∀ i,0≤P i) (P1 : ∑ i,P i=1) :
    KBin ((3/4)*P 1+P 2) (outRate p) ≤ (3/4:ℝ)*KL P (seedQ p) := by
  let z := (3/4:ℝ)*P 1+P 2
  have PT : P 0+P 1+P 2=1 := by simpa only [Fin.sum_univ_three, add_assoc] using P1
  have h0 : 0≤z := by dsimp [z]; linarith only [P0 1,P0 2]
  have h1 : z≤1 := by dsimp [z]; linarith only [P0 0,P0 1,PT]
  have qB := out_rate_box p hp
  have D (t : ℝ) : z*t-log (1-outRate p+outRate p*exp t)≤(3/4:ℝ)*KL P (seedQ p) := by
    let f (i : Fin 3) := t/(3/4)*seedBit i
    have L := FranklV22YZEndpointGibbs.log_moment_bound P (seedQ p) f P0 P1
      (seed_pos p hp)
    have F : FranklV22YZEndpointGibbs.E P f = t/(3/4)*z := by
      unfold FranklV22YZEndpointGibbs.E
      rw [Fin.sum_univ_three]
      have E0 : seedBit 0=0 := rfl
      have E1 : seedBit 1=3/4 := rfl
      have E2 : seedBit 2=1 := rfl
      simp only [f,z,E0,E1,E2]
      ring
    rw [F] at L
    unfold FranklV22YZEndpointGibbs.Z f at L
    have J := actual_source_log_moment_four p t hp
    linarith only [L,J]
  rcases eq_or_lt_of_le h0 with Z|Z
  · have PP1 : P 1=0 := by dsimp [z] at Z; linarith only [Z,P0 1,P0 2]
    have PP2 : P 2=0 := by dsimp [z] at Z; linarith only [Z,P0 1,P0 2]
    have PP0 : P 0=1 := by linarith only [PT,PP1,PP2]
    have E : KL P (seedQ p)=-log ((1-p)^2) := by
      unfold FranklV22YZEndpointGibbs.KL
      rw [Fin.sum_univ_three]
      simp [PP0,PP1,PP2,seedQ]
    have M := actual_normalized_moment_four p 0 hp le_rfl
    norm_num at M
    have L := log_le_log (pow_pos (sq_pos_of_pos (sub_pos.mpr hp.2)) 3) M
    simp only [log_pow] at L
    change KBin z (outRate p) ≤ _
    rw [←Z,E]
    unfold FranklV22YZEarlyCountCurvature.KL
    simp only [zero_mul,sub_zero,log_one,zero_sub,one_mul,zero_add,log_pow]
    norm_num at L ⊢
    linarith only [L]
  · rcases eq_or_lt_of_le h1 with O|O
    · have PP0 : P 0=0 := by dsimp [z] at O; linarith only [O,PT,P0 0,P0 1]
      have PP1 : P 1=0 := by dsimp [z] at O; linarith only [O,PT,P0 0,P0 1]
      have PP2 : P 2=1 := by linarith only [PT,PP0,PP1]
      have E : KL P (seedQ p)=-log (p^2) := by
        unfold FranklV22YZEndpointGibbs.KL
        rw [Fin.sum_univ_three]
        norm_num [PP0,PP1,PP2,seedQ,Fin.ext_iff]
      have wP : p≤outRate p := by
        have T : 0≤p*(1-p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
        norm_num [outRate,seedQ,Fin.ext_iff]
        nlinarith only [T]
      have pL := log_le_log hp.1 wP
      have lp := log_nonpos hp.1.le hp.2.le
      have lp2 : log (p^2)=2*log p := by rw [log_pow]; norm_num
      change KBin z (outRate p) ≤ _
      rw [O,E,lp2]
      unfold FranklV22YZEarlyCountCurvature.KL
      simp only [log_one,zero_sub,one_mul,sub_self,zero_mul,add_zero]
      linarith only [pL,lp]
    · obtain ⟨t,F⟩ := actual_Fenchel_interior_contact z (outRate p) ⟨Z,O⟩ qB
      unfold FranklV22YZBernoulliFenchel.Z at F
      change KBin z (outRate p) ≤ _
      calc
        _ = z*t-log (1-outRate p+outRate p*exp t) := by rw [←F]; ring
        _ ≤ _ := D t

end
end FranklHeldOrientationBinomialTiltFour
#print axioms FranklHeldOrientationBinomialTiltFour.actual_binomial_KL_four

