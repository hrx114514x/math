import Suite.PPTV24ProbeChoiDiamond
import Suite.PPTV24ProbeTensorTraceDistance
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ
local notation "L" => Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ

def probeTensorChannel (G : L) (n : ℕ) :
    Matrix (trialTower A n) (trialTower A n) ℂ →ₗ[ℂ]
      Matrix (trialTower B n) (trialTower B n) ℂ :=
  mapFromChoi (trialPower (PPTChoi.choi G) n)

theorem trialPower_pos (X : C) (hX : X.PosSemidef) (n : ℕ) :
    (trialPower X n).PosSemidef := by
  induction n with
  | zero =>
    have h : trialPower X 0=1 := by
      ext i j
      have q : i=j := by cases i; cases j; rfl
      subst j
      simp [trialPower]
    rw [h]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    exact (kronecker_psd_explicit _ _ hX ih).submatrix
      (Equiv.prodProdProdComm A (trialTower A n) B (trialTower B n))

theorem trialPower_marginal (X : C) (hX : marginalL X=1) (n : ℕ) :
    marginalL (trialPower X n)=1 := by
  induction n with
  | zero =>
    have hA : Fintype.card (trialTower B 0)=1 := rfl
    ext i j
    have e : i=j := Subsingleton.elim (α:=Unit) i j
    subst j
    simp [marginalL,trialPower,hA]
  | succ n ih =>
    ext i j
    have e : marginalL (trialPower X (n+1)) i j =
        marginalL X i.1 j.1 * marginalL (trialPower X n) i.2 j.2 := by
      simp only [marginalL,trialPower,Finset.sum_mul,Finset.mul_sum]
      change (∑ x : B×trialTower B n, _)=_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [e,hX,ih]
    rw [←Matrix.one_kronecker_one (m:=A) (n:=trialTower A n)]
    rfl

theorem probeChoi_marginal (G : L) (h : ∀ X,(G X).trace=X.trace) :
    marginalL (PPTChoi.choi G)=1 := by
  ext i j
  change (G (Matrix.stdBasisMatrix i j 1)).trace=(1:Matrix A A ℂ) i j
  rw [h]
  by_cases e : i=j
  · subst j
    simp
  · rw [Matrix.one_apply_ne' (Ne.symm e)]
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.diag_apply,Matrix.stdBasisMatrix,Matrix.of_apply]
    by_cases u : i=k
    · subst k
      simp [e,Ne.symm e]
    · simp [u,Ne.symm u]

theorem probeTensorChannel_tp (G : L) (h : ∀ X,(G X).trace=X.trace) (n : ℕ)
    (X : Matrix (trialTower A n) (trialTower A n) ℂ) : (probeTensorChannel G n X).trace=X.trace := by
  rw [probeTensorChannel,actual_input_trace_marginal,trialPower_marginal _ (probeChoi_marginal G h)]
  simp

theorem trialTower_card (n : ℕ) : Fintype.card (trialTower A n)=(Fintype.card A)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (A×trialTower A n)=_
    rw [Fintype.card_prod,ih,pow_succ']

theorem trialPower_complex_smul (X : C) (c : ℂ) (n : ℕ) :
    trialPower (c•X) n=c^n•trialPower X n := by
  induction n with
  | zero => simp [trialPower]
  | succ n ih =>
    ext i j
    simp only [trialPower,Matrix.smul_apply,smul_eq_mul,pow_succ]
    rw [show trialPower (c•X) n (i.1.2,i.2.2) (j.1.2,j.2.2)=
       c^n * trialPower X n (i.1.2,i.2.2) (j.1.2,j.2.2) from congrFun (congrFun ih _) _]
    ring

theorem probeTensorChannel_normalized (G : L) (n : ℕ) :
    probeChoiState (probeTensorChannel G n)=trialPower (probeChoiState G) n := by
  rw [probeChoiState,probeTensorChannel,choi_mapFromChoi,probeChoiState,trialPower_complex_smul,trialTower_card]
  push_cast
  rw [inv_pow]

theorem probeTensorChannel_ptWord (G : L) (hG : (ptWord (PPTChoi.choi G)).PosSemidef) (n : ℕ) :
    (ptWord (PPTChoi.choi (probeTensorChannel G n))).PosSemidef := by
  rw [probeTensorChannel,choi_mapFromChoi]
  have h (X : C) (n : ℕ) : ptWord (trialPower X n)=trialPower (ptWord X) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      ext i j
      change ptWord X (i.1.1,i.2.1) (j.1.1,j.2.1)*
        ptWord (trialPower X n) (i.1.2,i.2.2) (j.1.2,j.2.2)=_
      rw [ih]
      rfl
  rw [h]
  exact trialPower_pos _ hG n

theorem probe_tensor_channel_diamond_amplification (G : L)
    (g : (PPTChoi.choi G).PosSemidef) (tp : ∀ X,(G X).trace=X.trace)
    (e : ¬productSeparable (probeChoiState G))
    (ε : ℝ) (ep : 0<ε) (e2 : ε≤2) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ∀ F : Matrix (trialTower A n) (trialTower A n) ℂ →ₗ[ℂ]
          Matrix (trialTower B n) (trialTower B n) ℂ,
        (∀ X,(F X).trace=X.trace) → productSeparable (PPTChoi.choi F) →
        ¬ProjectiveDiamondLE (probeTensorChannel G n-F) (2-ε) := by
  have gp : (probeChoiState G).PosSemidef :=
    LeanSuite.GlueV10.real_smul_psd _ (inv_nonneg.mpr (Nat.cast_nonneg _)) g
  obtain ⟨N,hN⟩ := actual_probe_tensor_trace_distance _ gp (probeChoi_state_trace G tp) e ε ep
  refine ⟨N,?_⟩
  intro n nn F tf sf
  have sp : productSeparable (probeChoiState F) :=
    productSeparable_nonneg_smul _ sf _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply diamond_lower_from_probeChoi _ _ _ (sub_nonneg.mpr e2)
  rw [probeTensorChannel_normalized]
  exact hN n nn _ sp (probeChoi_state_trace F tf)

#print axioms probe_tensor_channel_diamond_amplification
#print axioms probeTensorChannel_ptWord
#print axioms probeTensorChannel_tp
end
end LeanSuite.PPTSlot
