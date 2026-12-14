import Suite.PPTV24ProbeActualCompleteness
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B U V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
local notation "W" => ((A×U)×(B×V))
local notation "R" => (U×V)
local notation "H" => (A×B)
local notation "D" => Matrix W W ℂ

def localEffectPull (E : Matrix A A ℂ) (F : Matrix B B ℂ) (Q : Matrix R R ℂ) : D :=
  fun i j => E i.1.1 j.1.1*F i.2.1 j.2.1*Q (i.1.2,i.2.2) (j.1.2,j.2.2)

theorem localEffectPull_psd (E : Matrix A A ℂ) (F : Matrix B B ℂ) (Q : Matrix R R ℂ)
    (e : E.PosSemidef) (f : F.PosSemidef) (q : Q.PosSemidef) :
    (localEffectPull E F Q).PosSemidef := by
  exact (kronecker_psd_explicit _ _ (kronecker_psd_explicit _ _ e f) q).submatrix
    (Equiv.prodProdProdComm A U B V)

theorem localEffectPull_add (E : Matrix A A ℂ) (F : Matrix B B ℂ) (Q Q' : Matrix R R ℂ) :
    localEffectPull E F (Q+Q')=localEffectPull E F Q+localEffectPull E F Q' := by
  ext i j
  simp [localEffectPull,mul_add]

theorem localEffectPull_total [Nonempty A] [Nonempty B] :
    (∑ i : probeOutcome A × probeOutcome B,
        localEffectPull (localProbeEffect i.1) (localProbeEffect i.2) (1:Matrix R R ℂ))=(1:D) := by
  ext i j
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  simp only [localEffectPull,←Finset.sum_mul,←Finset.mul_sum]
  have h {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (p q : S) :
      (∑ k : probeOutcome S, localProbeEffect k p q)=(1:Matrix S S ℂ) p q := by
    rw [←Matrix.sum_apply,localProbeEffect_sum]
  rw [h,h]
  let c := Equiv.prodProdProdComm A U B V
  change ((((1:Matrix A A ℂ)⊗ₖ(1:Matrix B B ℂ))⊗ₖ(1:Matrix R R ℂ)) (c i) (c j))=_
  rw [Matrix.one_kronecker_one,Matrix.one_kronecker_one]
  simp [Matrix.one_apply]

theorem localEffectPull_trace (E : Matrix A A ℂ) (F : Matrix B B ℂ) (Q : Matrix R R ℂ) (X : D) :
    (localEffectPull E F Q * X).trace=(Q*measureRest E F X).trace := by
  let c := Equiv.prodProdProdComm A U B V
  let J (r r' : R) (h h' : H) :=
    E h.1 h'.1*F h.2 h'.2*Q r r'*X (c.symm (h',r')) (c.symm (h,r))
  have left : (localEffectPull E F Q*X).trace = ∑ r : R,∑ h : H,∑ r' : R,∑ h' : H,J r r' h h' := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    rw [←Fintype.sum_prod_type (f:=fun p : R×H => ∑ r' : R,∑ h' : H,J p.1 r' p.2 h')]
    apply Fintype.sum_equiv (c.trans (Equiv.prodComm H R))
    intro i
    change _ = ∑ r' : R,∑ h' : H,J (c i).2 r' (c i).1 h'
    rw [←Fintype.sum_prod_type (f:=fun p : R×H => J (c i).2 p.1 (c i).1 p.2)]
    apply Fintype.sum_equiv (c.trans (Equiv.prodComm H R))
    intro j
    rfl
  have right : (Q*measureRest E F X).trace=∑ r : R,∑ r' : R,∑ h : H,∑ h' : H,J r r' h h' := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,measureRest,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro r' _
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (s:= (Finset.univ : Finset A)) (t:= (Finset.univ : Finset B))]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a' _
    apply Finset.sum_congr rfl
    intro b' _
    dsimp [J,c]
    ring
  rw [left,right]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_comm


variable [Nonempty A] [Nonempty B]
local notation "P" => probeOutcome A × probeOutcome B

def probeTrialEffect (z : P→ℝ) (T : ℝ) (b : Bool) :
    (n : ℕ) → ℝ → trialMatrix A B n
  | 0,x => if (decide (T≤x))=b then 1 else 0
  | n+1,x => ∑ i : P, localEffectPull (localProbeEffect i.1) (localProbeEffect i.2)
      (probeTrialEffect z T b n (x+z i))

theorem probeTrialEffect_psd (z : P→ℝ) (T : ℝ) (b : Bool) (n : ℕ) (x : ℝ) :
    (probeTrialEffect z T b n x).PosSemidef := by
  induction n generalizing x with
  | zero =>
    rw [probeTrialEffect]
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  | succ n ih =>
    rw [probeTrialEffect]
    generalize (Finset.univ : Finset P) = s
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0:trialMatrix A B (n+1)).PosSemidef)
    | insert i s hi isum =>
      rw [Finset.sum_insert hi]
      exact (localEffectPull_psd _ _ _ (localProbeEffect_PSD i.1) (localProbeEffect_PSD i.2)
        (ih (x+z i))).add isum

theorem probeTrialEffect_complement (z : P→ℝ) (T : ℝ) (n : ℕ) (x : ℝ) :
    probeTrialEffect z T true n x+probeTrialEffect z T false n x=1 := by
  induction n generalizing x with
  | zero =>
    rw [probeTrialEffect,probeTrialEffect]
    by_cases h : T≤x <;> simp [h]
  | succ n ih =>
    rw [probeTrialEffect,probeTrialEffect,←Finset.sum_add_distrib]
    calc
      _ = ∑ i : P,localEffectPull (localProbeEffect i.1) (localProbeEffect i.2)
          (1 : trialMatrix A B n) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [←localEffectPull_add]
        exact congrArg (localEffectPull (localProbeEffect i.1) (localProbeEffect i.2)) (ih (x+z i))
      _ = _ := localEffectPull_total

theorem probeTrialEffect_acceptance (z : P→ℝ) (T : ℝ) (n : ℕ) (x : ℝ)
    (X : trialMatrix A B n) :
    (probeTrialEffect z T true n x*X).trace.re=actualProbeAccept z T n X x := by
  induction n generalizing x with
  | zero =>
    rw [probeTrialEffect,actualProbeAccept]
    by_cases h : T≤x <;> simp [h]
  | succ n ih =>
    rw [probeTrialEffect,actualProbeAccept,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [localEffectPull_trace]
    exact ih _ _

#print axioms probeTrialEffect_psd
#print axioms probeTrialEffect_complement
#print axioms probeTrialEffect_acceptance

end
end LeanSuite.PPTSlot
