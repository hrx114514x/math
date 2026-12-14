import Suite.FranklV22YZExteriorS4

namespace FranklV22YZExteriorS4IStar
open Real Finset FranklV22YZEndpointGibbs FranklV22YZReferenceCount
open scoped BigOperators
variable {A : Type*} [Fintype A]

theorem supported_scaled_Gibbs (p q f : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1) (sup : ∀ z,0<p z→0<q z)
    (c : ℝ) (C0 : 0<c) :
    E p f≤c*KL p q+c*log (Z q (fun z=>f z/c)) := by
  let y := fun z=>exp (f z/c)
  let z := Z q (fun z=>f z/c)
  have Z0 : 0<z := by
    have W : ∃ a,0<q a := by
      by_contra! N
      have S := sum_nonpos (s:=univ) (fun a _=>N a)
      rw [q1] at S
      norm_num at S
    obtain ⟨a,P⟩ := W
    unfold z Z
    exact sum_pos' (fun i _=>mul_nonneg (q0 i) (exp_pos _).le)
      ⟨a,mem_univ _,mul_pos P (exp_pos _)⟩
  have S (i : A) (P : p i≠0) := sup i (lt_of_le_of_ne (p0 i) (Ne.symm P))
  have G := actual_count_gibbs p q y z Z0 p1 S (fun i _=>exp_pos _)
  change E p (fun i=>log (y i))=log z+KL p q-KL p (fun i=>q i*y i/z) at G
  have K : 0≤KL p (fun i=>q i*y i/z) := by
    apply KL_supported_nonneg p _ p0 p1
    · exact fun i=>div_nonneg (mul_nonneg (q0 i) (exp_pos _).le) Z0.le
    · rw [←sum_div]
      exact div_self Z0.ne'
    · intro i P
      exact div_pos (mul_pos (sup i P) (exp_pos _)) Z0
  have L : E p (fun i=>log (y i)) = E p f/c := by
    unfold E y
    simp_rw [log_exp,←mul_div_assoc,sum_div]
  rw [L] at G
  have X : E p f/c≤KL p q+log z := by linarith only [G,K]
  change E p f≤c*KL p q+c*log z
  calc
    _ ≤ (KL p q+log z)*c := (div_le_iff₀ C0).mp X
    _ = _ := by ring

theorem actual_S4_likelihood_switch_charge (p q fA fB : A→ℝ)
    (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1) (q0 : ∀ z,0≤q z) (q1 : ∑ z,q z=1)
    (sup : ∀ z,0<p z→0<q z) (c ψ : ℝ) (C0 : 0<c) (ψ0 : 0≤ψ)
    (local_endpoint : min (E p fA) (E p fB)≤ψ+KL p q) :
    let W := fun z=>fA z-fB z
    let LA := c*max 0 (log (Z q (fun z=>W z/c)))
    let LB := c*max 0 (log (Z q (fun z=> -W z/c)))
    max 0 (max (E p fA-LA) (E p fB-LB)) ≤ ψ+(1+c)*KL p q := by
  dsimp only
  let W := fun z=>fA z-fB z
  have D0 := KL_supported_nonneg p q p0 p1 q0 q1 sup
  have A := supported_scaled_Gibbs p q W p0 p1 q0 q1 sup c C0
  have B := supported_scaled_Gibbs p q (fun z=> -W z) p0 p1 q0 q1 sup c C0
  have EA : E p W=E p fA-E p fB := by unfold E W; simp_rw [mul_sub,sum_sub_distrib]
  have EB : E p (fun z=> -W z)=E p fB-E p fA := by
    unfold E W
    simp_rw [neg_sub,mul_sub,sum_sub_distrib]
  rw [EA] at A
  rw [EB] at B
  have AC := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (log (Z q (fun z=>W z/c)))) C0.le
  have BC := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (log (Z q (fun z=> -W z/c)))) C0.le
  have AZ := mul_nonneg C0.le (le_max_left (0:ℝ) (log (Z q (fun z=>W z/c))))
  have BZ := mul_nonneg C0.le (le_max_left (0:ℝ) (log (Z q (fun z=> -W z/c))))
  have C := mul_nonneg C0.le D0
  change max 0 (max (E p fA-c*max 0 (log (Z q (fun z=>W z/c))))
    (E p fB-c*max 0 (log (Z q (fun z=> -W z/c)))))≤_
  apply max_le (add_nonneg ψ0 (mul_nonneg (by linarith only [C0]) D0))
  apply max_le
  · rcases le_total (E p fA) (E p fB) with L|L
    · rw [min_eq_left L] at local_endpoint
      linarith only [local_endpoint,AZ,C]
    · rw [min_eq_right L] at local_endpoint
      linarith only [local_endpoint,A,AC]
  · rcases le_total (E p fA) (E p fB) with L|L
    · rw [min_eq_left L] at local_endpoint
      linarith only [local_endpoint,B,BC]
    · rw [min_eq_right L] at local_endpoint
      linarith only [local_endpoint,BZ,C]

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_S4_likelihood_switch_charge
