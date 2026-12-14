import Suite.FranklV22YZExteriorEntropyPolynomialLower

namespace FranklV22YZExteriorEntropyPoly
open Set Finset Real FranklV10MaskedConstants FranklV10MaskedCurvature
open scoped BigOperators

noncomputable def G (N : ℕ) (x : ℝ) := ∑ j∈range N,rate j*(1-2*x)^(2*j+1)
theorem H_deriv (N : ℕ) (x : ℝ) : HasDerivAt (H N) (G N x) x :=
  HasDerivAt.sum (fun j _=>term_deriv j x)

theorem G_deriv (N : ℕ) (x : ℝ) :
    HasDerivAt (G N) (-4*∑ j∈range N,((1-2*x)^2)^j) x := by
  have K : HasDerivAt (fun x : ℝ=>1-2*x) (-2) x := by
    convert (((hasDerivAt_id x).const_mul (2:ℝ)).const_sub 1) using 1 <;> simp
  have S (j : ℕ) :
      HasDerivAt (fun x : ℝ=>rate j*(1-2*x)^(2*j+1)) (-4*((1-2*x)^2)^j) x := by
    convert ((K.pow (2*j+1)).const_mul (rate j)) using 1
    rw [show 2*j+1-1=2*j by omega,←pow_mul]
    push_cast
    unfold rate
    have J : 0≤(j:ℝ) := Nat.cast_nonneg _
    field_simp [show (2*(j:ℝ)+1) ≠ 0 by positivity]
    <;> ring
  have R := HasDerivAt.sum (u:=range N) (fun j _=>S j)
  simpa only [G,Finset.mul_sum] using R

theorem entropy_minus_polynomial_mono (N : ℕ) :
    MonotoneOn (fun x=>bitEntropy x-H N x) (Icc (0:ℝ) (1/2)) := by
  let L := fun x=>entropySlope x-G N x
  have L' {x : ℝ} (X : x∈Ioo (0:ℝ) 1) :
      HasDerivAt L (-(1/(x*(1-x)))+4*∑ j∈range N,((1-2*x)^2)^j) x := by
    convert (entropySlope_deriv X.1 X.2).sub (G_deriv N x) using 1 <;> ring
  have A : AntitoneOn L (Ioc (0:ℝ) (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · intro x X
      exact (L' ⟨X.1,X.2.trans_lt (by norm_num)⟩).continuousAt.continuousWithinAt
    · intro x X
      rw [interior_Ioc] at X
      exact (L' ⟨X.1,X.2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
    · intro x X
      rw [interior_Ioc] at X
      have x1 : x<1 := X.2.trans (by norm_num)
      rw [(L' ⟨X.1,x1⟩).deriv]
      let a := (1-2*x)^2
      have a0 : 0≤a := sq_nonneg _
      have M : 1-a=4*(x*(1-x)) := by dsimp [a]; ring
      have ap : 0<1-a := by rw [M]; exact mul_pos (by norm_num) (mul_pos X.1 (sub_pos.mpr x1))
      have E : (∑ j∈range N,a^j)*(1-a)=1-a^N := by
        clear L' L
        induction N with
        | zero => simp
        | succ N ih =>
          rw [sum_range_succ,add_mul,ih,pow_succ]
          ring
      have T : (∑ j∈range N,a^j)≤1/(1-a) := by
        apply (le_div_iff₀ ap).2
        rw [E]
        exact sub_le_self _ (pow_nonneg a0 _)
      change -(1/(x*(1-x)))+4*(∑ j∈range N,a^j)≤0
      have R := mul_le_mul_of_nonneg_left T (by norm_num : (0:ℝ)≤4)
      rw [M] at R
      have W : 4*(1/(4*(x*(1-x))))=1/(x*(1-x)) := by field_simp [X.1.ne',(sub_pos.mpr x1).ne']
      rw [W] at R
      linarith only [R]
  have half : L (1/2)=0 := by
    unfold L entropySlope G
    rw [show (1:ℝ)-1/2=1/2 by norm_num,show (1:ℝ)-2*(1/2)=0 by norm_num]
    simp
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · apply Continuous.continuousOn
    have h1 := continuous_negMulLog
    have h2 := continuous_negMulLog.comp (show Continuous (fun x : ℝ=>1-x) by fun_prop)
    unfold negMulLog at h1 h2
    unfold bitEntropy FranklV10Coupling.entropyTerm H term
    fun_prop
  · intro x X
    rw [interior_Icc] at X
    exact ((bitEntropy_deriv X.1 (X.2.trans (by norm_num))).sub (H_deriv N x)).differentiableAt.differentiableWithinAt
  · intro x X
    rw [interior_Icc] at X
    rw [((bitEntropy_deriv X.1 (X.2.trans (by norm_num))).sub (H_deriv N x)).deriv]
    change 0≤L x
    rw [←half]
    exact A ⟨X.1,X.2.le⟩ ⟨by norm_num,le_rfl⟩ X.2.le

theorem actual_B3_entropy_minus_poly_difference (N : ℕ) {u v : ℝ}
    (U : 0≤u) (V : 0≤v) (UV : u+v≤1/2) :
    H N (u+v)-H N u ≤ bitEntropy (u+v)-bitEntropy u := by
  have R := entropy_minus_polynomial_mono N
    ⟨U,(le_add_of_nonneg_right V).trans UV⟩ ⟨add_nonneg U V,UV⟩ (le_add_of_nonneg_right V)
  change bitEntropy u-H N u ≤ bitEntropy (u+v)-H N (u+v) at R
  linarith only [R]

theorem H_symm (N : ℕ) (x : ℝ) : H N (1-x)=H N x := by
  unfold H
  apply sum_congr rfl
  intro j _
  unfold term
  rw [show 1-2*(1-x)= -(1-2*x) by ring,neg_pow]
  rw [show (-1:ℝ)^(2*(j+1))=1 by rw [pow_mul]; norm_num,one_mul]

theorem H_monotone_half (N : ℕ) : MonotoneOn (H N) (Icc (0:ℝ) (1/2)) := by
  intro x X y Y L
  unfold H
  apply sum_le_sum
  intro j _
  unfold term
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  exact pow_le_pow_left₀ (by linarith only [Y.2]) (by linarith only [L]) _

theorem H_fold (N : ℕ) (x : ℝ) : H N (min x (1-x))=H N x := by
  rcases le_total x (1-x) with P|P
  · rw [min_eq_left P]
  · rw [min_eq_right P,H_symm]

theorem entropy_fold (x : ℝ) : bitEntropy (min x (1-x))=bitEntropy x := by
  rcases le_total x (1-x) with P|P
  · rw [min_eq_left P]
  · rw [min_eq_right P]
    unfold bitEntropy
    rw [show (1:ℝ)-(1-x)=x by ring]
    exact add_comm _ _

/-- Literal positive-part entropy increment dominates the finite polynomial increment.
No exclusion at endpoints or assumption that u+v lies below one half. -/
theorem actual_B3_entropy_positive_part_comparison (N : ℕ) {u v : ℝ}
    (U : 0≤u) (V : 0≤v) (UV : u+v≤1) :
    H N (u+v)-H N u ≤ max 0 (bitEntropy (u+v)-bitEntropy u) := by
  let x := min u (1-u)
  let y := min (u+v) (1-(u+v))
  have foldI {a : ℝ} (A : a∈Icc (0:ℝ) 1) : min a (1-a)∈Icc (0:ℝ) (1/2) := by
    refine ⟨le_min A.1 (sub_nonneg.mpr A.2),?_⟩
    rcases le_total a (1/2) with B|B
    · exact (min_le_left _ _).trans B
    · exact (min_le_right _ _).trans (by linarith only [B])
  have X : x∈Icc (0:ℝ) (1/2) := foldI ⟨U,(le_add_of_nonneg_right V).trans UV⟩
  have Y : y∈Icc (0:ℝ) (1/2) := foldI ⟨add_nonneg U V,UV⟩
  rw [←H_fold N (u+v),←H_fold N u,←entropy_fold (u+v),←entropy_fold u]
  change H N y-H N x ≤ max 0 (bitEntropy y-bitEntropy x)
  rcases le_total x y with L|L
  · have E := entropy_minus_polynomial_mono N X Y L
    change bitEntropy x-H N x ≤ bitEntropy y-H N y at E
    exact (show H N y-H N x ≤ bitEntropy y-bitEntropy x by linarith only [E]).trans (le_max_right _ _)
  · exact (sub_nonpos.mpr (H_monotone_half N Y X L)).trans (le_max_left _ _)

end FranklV22YZExteriorEntropyPoly
#print axioms FranklV22YZExteriorEntropyPoly.actual_B3_entropy_minus_poly_difference
#print axioms FranklV22YZExteriorEntropyPoly.actual_B3_entropy_positive_part_comparison

