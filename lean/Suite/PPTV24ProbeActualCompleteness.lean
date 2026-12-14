import Suite.PPTV24ProbeActualSoundness
namespace LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "P" => probeOutcome A × probeOutcome B
local notation "C" => Matrix (A×B) (A×B) ℂ

def trialPower (ω : C) : (n : ℕ) → trialMatrix A B n
  | 0 => fun _ _ => 1
  | n+1 => fun i j =>
      ω (i.1.1,i.2.1) (j.1.1,j.2.1) * trialPower ω n (i.1.2,i.2.2) (j.1.2,j.2.2)

theorem probe_trialPower_instrument (ω : C) (n : ℕ) (i : P) :
    measureRest (localProbeEffect i.1) (localProbeEffect i.2) (trialPower ω (n+1)) =
    (((localProbeEffect i.1⊗ₖlocalProbeEffect i.2)*ω).trace) • trialPower ω n := by
  ext u v
  simp only [measureRest,trialPower,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Finset.sum_mul]
  simp_rw [←mul_assoc]
  apply Finset.sum_congr rfl
  intro a' _
  rw [Finset.sum_comm (s:=(Finset.univ : Finset B)) (t:=(Finset.univ : Finset A))]

theorem actualProbeAccept_smul (z : P→ℝ) (T : ℝ) (n : ℕ) (X : trialMatrix A B n) (x c : ℝ) :
    actualProbeAccept z T n ((c:ℂ)•X) x=c*actualProbeAccept z T n X x := by
  induction n generalizing x with
  | zero =>
    simp [actualProbeAccept,Matrix.trace_smul,Complex.mul_re]
  | succ n ih =>
    rw [actualProbeAccept,actualProbeAccept,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change actualProbeAccept z T n (measureRestLinear (localProbeEffect i.1) (localProbeEffect i.2) ((c:ℂ)•X)) _=_
    rw [map_smul]
    exact ih _ _

theorem trace_hermitian_product_real {D : Type} [Fintype D] (E X : Matrix D D ℂ)
    (e : E.IsHermitian) (x : X.IsHermitian) : ((E*X).trace.re:ℂ)=(E*X).trace := by
  have h : star (E*X).trace=(E*X).trace := by
    rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
      (show Eᴴ=E from e),(show Xᴴ=X from x),Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp [Complex.conj_eq_iff_im.mp h]

theorem actual_trusted_law (ω : C) (hω : ω.IsHermitian) (z : P→ℝ) (T : ℝ) (n : ℕ) (x : ℝ) :
    actualProbeAccept z T n (trialPower ω n) x =
      adaptiveAccept (fun (_ : Unit) i => probeLawLinear ω i) (fun _ _ => ()) z T n () x := by
  induction n generalizing x with
  | zero =>
    have hA : Fintype.card (trialTower A 0)=1 := rfl
    have hB : Fintype.card (trialTower B 0)=1 := rfl
    simp [actualProbeAccept,adaptiveAccept,trialPower,Matrix.trace,Matrix.diag_apply,hA,hB]
  | succ n ih =>
    rw [actualProbeAccept,adaptiveAccept]
    apply Finset.sum_congr rfl
    intro i _
    rw [probe_trialPower_instrument,←trace_hermitian_product_real]
    · change actualProbeAccept z T n ((↑(probeLawLinear ω i):ℂ)•trialPower ω n) (x+z i)=_
      rw [actualProbeAccept_smul,ih]
    · exact (kronecker_psd_explicit _ _ (localProbeEffect_PSD i.1) (localProbeEffect_PSD i.2)).isHermitian
    · exact hω

theorem adaptiveProbe_complement {O : Type} [Fintype O] (K : O→ℝ)
    (Kp : ∀ i,0≤K i) (K1 : ∑ i,K i=1) (z : O→ℝ) (T : ℝ) (n : ℕ) (x y : ℝ) :
    1 ≤ adaptiveAccept (fun (_ : Unit) => K) (fun _ _ => ()) z T n () x +
      adaptiveAccept (fun (_ : Unit) => K) (fun _ _ => ()) (fun i => 1-z i)
      (n+x+y-T) n () y := by
  induction n generalizing x y with
  | zero =>
    simp only [adaptiveAccept,Nat.cast_zero,zero_add]
    split_ifs <;> linarith
  | succ n ih =>
    calc
      1 = ∑ i,K i := K1.symm
      _ ≤ _ := by
        rw [adaptiveAccept,adaptiveAccept,←Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have eq : ((n+1:ℕ):ℝ)+x+y-T=(n:ℝ)+(x+z i)+(y+(1-z i))-T := by push_cast; ring
        rw [eq,←mul_add]
        exact le_mul_of_one_le_right (Kp i) (ih _ _)

#print axioms actual_trusted_law
#print axioms adaptiveProbe_complement
end
end LeanSuite.PPTSlot
