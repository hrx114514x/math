import Suite.PPTV22PaddedCertificate
import Suite.PPTV22PerturbationStable
import Suite.PPTV22LeastIndex

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "J" => PPTChoi.choi

theorem normalized_buffer_survives (G : M→ₗ[ℂ]M) (n : ℕ)
    (hU : G 1=1) (hT : ∀ X, (G X).trace=X.trace)
    (hn : ¬productSeparable (J (iterPositive G n))) (t : ℝ) (t0 : 0<t) (t1 : t<1) :
    ∃ r : ℕ, 0<r ∧
      let P := assembledBlockLinearMap (padTypes A r) (padMaps G r)
      let T := (t:ℂ)•P+(1-(t:ℂ))•depolarizeMap
      ¬productSeparable (J (iterPositive T n)) := by
  let a := t^(n+1)
  let b := 1-a
  have ap : 0<a := pow_pos t0 _
  have b0 : 0≤b := sub_nonneg.mpr (pow_le_one₀ t0.le t1.le)
  obtain ⟨δ,δp,hδ⟩ := nonseparability_stable_identity _ hn
  obtain ⟨r,rb⟩ := exists_nat_gt (max 0 (b/(a*δ)))
  have rpos : 0<r := by exact_mod_cast ((le_max_left _ _).trans_lt rb)
  have dpos : 0<((Fintype.card A+r:ℕ):ℝ) := by exact_mod_cast Nat.add_pos_right _ rpos
  refine ⟨r,rpos,?_⟩
  dsimp only
  intro he
  have c := any_choi_separable_compression (padTypes A r) _ he false false
  rw [padded_power_noise_corner G r n rpos (t:ℂ) hT hU] at c
  let x := b / ((Fintype.card A+r:ℕ):ℝ) / a
  have x0 : 0≤x := by dsimp [x]; positivity
  have xd : x<δ := by
    apply (div_lt_iff₀ ap).mpr
    apply (div_lt_iff₀ dpos).mpr
    have big : b/(a*δ) < ((Fintype.card A+r:ℕ):ℝ) :=
      ((le_max_right _ _).trans_lt rb).trans_le (by exact_mod_cast Nat.le_add_left r _)
    have rest := (div_lt_iff₀ (mul_pos ap δp)).mp big
    nlinarith
  have eq : (t:ℂ)^(n+1)•J (iterPositive G n)+
      ((1-(t:ℂ)^(n+1))*((Fintype.card A+r:ℕ):ℂ)⁻¹)•(1:Matrix (A×A) (A×A) ℂ)
      =(a:ℂ)•(J (iterPositive G n)+x•1) := by
    rw [smul_add]
    have ae : (t:ℂ)^(n+1)=(a:ℂ) := by simp [a]
    rw [ae]
    congr 1
    change ((1-(a:ℂ))*((Fintype.card A+r:ℕ):ℂ)⁻¹)•(1:Matrix (A×A) (A×A) ℂ)
      =(a:ℂ)•((x:ℂ)•1)
    rw [smul_smul,← Complex.ofReal_mul]
    congr 2
    dsimp [x,b]
    push_cast
    have aNZ : (a:ℂ)≠0 := by exact_mod_cast ap.ne'
    have dNZ : ((Fintype.card A+r:ℕ):ℂ)≠0 := by exact_mod_cast dpos.ne'
    field_simp
    ring
  rw [eq,productSeparable_positive_scale_iff _ a ap] at c
  exact hδ x (by simpa [abs_of_nonneg x0] using xd) c

#print axioms normalized_buffer_survives
end
end LeanSuite.PPTSlot
