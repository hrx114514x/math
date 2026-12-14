import Suite.PrattResumeLabelMertensBand
import Suite.PrattResumeHarmonicBudget

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual closed prime band exp(u)≤q≤exp(v) in the source proof. -/
def prattIteratesFactorBand (u v : ℝ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊Real.exp v⌋₊).filter Nat.Prime).filter (fun q=>u≤Real.log (q:ℝ))

theorem pratt_iterates_factor_band_mem (u v : ℝ) (q : ℕ) :
    q∈prattIteratesFactorBand u v ↔ q.Prime ∧ Real.exp u≤(q:ℝ) ∧ (q:ℝ)≤Real.exp v := by
  unfold prattIteratesFactorBand
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨⟨_,hu⟩,hp⟩,hl⟩
    exact ⟨hp,(Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mp hl,hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨⟨hp.one_lt.le,hu⟩,hp⟩,(Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mpr hl⟩

/-- Use the actual closed interval as in the text. Compared to
the strict-lower Mertens band only one prime can be added. -/
theorem pratt_iterates_factor_band_reciprocal (u v : ℝ) (hu : 1≤u) (huv : u≤v) :
    |(∑ p∈prattIteratesFactorBand u v,1/(p:ℝ))-(Real.log v-Real.log u)| ≤
      2*prattLabelMertensError/u+1 := by
  let Q := (Finset.Icc 1 ⌊Real.exp v⌋₊).filter Nat.Prime
  let A := Q.filter (fun p : ℕ=>u<Real.log (p:ℝ))
  let B := Q.filter (fun p : ℕ=>u=Real.log (p:ℝ))
  have hA : A⊆prattIteratesFactorBand u v :=
    fun _ h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.le⟩
  have hEq : prattIteratesFactorBand u v=A∪B := by
    ext p
    simp only [prattIteratesFactorBand,Finset.mem_filter,Finset.mem_union,A,B,Q]
    constructor
    · rintro ⟨h,h'⟩
      rcases lt_or_eq_of_le h' with H|H
      · exact Or.inl ⟨h,H⟩
      · exact Or.inr ⟨h,H⟩
    · rintro (⟨h,h'⟩|⟨h,h'⟩)
      · exact ⟨h,h'.le⟩
      · exact ⟨h,h'.le⟩
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact ((Finset.mem_filter.mp h₁).2.ne) (Finset.mem_filter.mp h₂).2
  have hC : B.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hq).2
    have hpP : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hqP : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have he := congrArg Real.exp (h₁.symm.trans h₂)
    rw [Real.exp_log (by exact_mod_cast hpP.pos),Real.exp_log (by exact_mod_cast hqP.pos)] at he
    exact_mod_cast he
  have hB : (∑ p∈B,1/(p:ℝ))≤1 := by
    calc
      _ ≤ ∑ _p∈B,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpP : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hpR : (1:ℝ)≤p := by exact_mod_cast hpP.one_lt.le
        exact (div_le_one (by linarith)).mpr hpR
      _ ≤ _ := by simpa using (show (B.card:ℝ)≤1 by exact_mod_cast hC)
  have HB := pratt_label_mertens_band_mass u v hu huv
  change |(∑ p∈A,1/(p:ℝ))-(Real.log v-Real.log u)|≤_ at HB
  rw [hEq,Finset.sum_union hDis]
  have hB0 : 0≤∑ p∈B,1/(p:ℝ) := Finset.sum_nonneg (fun _ _=>by positivity)
  obtain ⟨HB₁,HB₂⟩ := abs_le.mp HB
  exact abs_le.mpr ⟨by linarith only [HB₁,hB0],by linarith only [HB₂,hB]⟩

/-- The prime-shift first-moment weight 1/(q−1) differs from the
ordinary reciprocal mass by at most one for any finite prime band. -/
theorem pratt_iterates_factor_band_shift_mass (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime) :
    0≤(∑ p∈P,1/((p:ℝ)-1))-(∑ p∈P,1/(p:ℝ)) ∧
       (∑ p∈P,1/((p:ℝ)-1))-(∑ p∈P,1/(p:ℝ))≤1 := by
  have hId (p : ℕ) (hp : p∈P) : 1/((p:ℝ)-1)-1/(p:ℝ)=1/((p:ℝ)*((p:ℝ)-1)) := by
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (hP p hp).two_le
    field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
    <;> ring
  rw [←Finset.sum_sub_distrib,Finset.sum_congr rfl hId]
  constructor
  · exact Finset.sum_nonneg (fun p hp=>by
      have hp2 : (2:ℝ)≤p := by exact_mod_cast (hP p hp).two_le
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
  · let N := max 1 (P.sup id)
    have hN : 1≤N := le_max_left _ _
    have Hsub : P⊆Finset.Icc 2 N := fun p hp=>Finset.mem_Icc.mpr
      ⟨(hP p hp).two_le,(Finset.le_sup (f:=id) hp).trans (le_max_right _ _)⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun p hp _=>by
      have hp2 : (2:ℝ)≤p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))).trans
    rw [pratt_reciprocal_adjacent_sum N hN]
    exact sub_le_self _ (by positivity)

#print axioms pratt_iterates_factor_band_reciprocal
#print axioms pratt_iterates_factor_band_shift_mass
end
end Pratt
