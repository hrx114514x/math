import Suite.PPTV24ProbeTensorComposition
import Suite.PPTV24ProbeTensorInvariants
import Suite.PPTV24ProbeTensorSeparable
import Suite.PPTV23ClockChannel
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
local notation "J" => PPTChoi.choi
local notation "Mat" => fun A : Type => Matrix A A ℂ

theorem trialPower_normalized_separable_iff {A B : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    (X : Matrix (A×B) (A×B) ℂ) (t : X.trace=1) (n : ℕ) :
    productSeparable (trialPower X (n+1)) ↔ productSeparable X := by
  refine ⟨fun h => ?_,fun h => trialPower_separable _ h _⟩
  have e : firstMarginal (trialPower X (n+1))=X := by
    ext i j
    rw [firstMarginal_apply]
    change (∑ u : trialTower A n,∑ v : trialTower B n,
      X i j * trialPower X n (u,v) (u,v))=_
    simp_rw [←Finset.mul_sum]
    have z : (∑ u : trialTower A n,∑ v : trialTower B n,
      trialPower X n (u,v) (u,v))=(trialPower X n).trace := by
      simp [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
    rw [z,trialPower_trace,t,one_pow,mul_one]
  exact e ▸ firstMarginal_separable _ h

theorem productSeparable_probeChoi_iff {A B : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    (G : Mat A→ₗ[ℂ]Mat B) : productSeparable (probeChoiState G) ↔ productSeparable (J G) := by
  let d : ℝ := Fintype.card A
  have p : 0<d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  constructor
  · intro h
    have x := productSeparable_nonneg_smul _ h d p.le
    change productSeparable (d•(d⁻¹•(J G))) at x
    rwa [smul_smul,mul_inv_cancel₀ p.ne',one_smul] at x
  · intro h
    exact productSeparable_nonneg_smul _ h _ (inv_nonneg.mpr p.le)

theorem exact_bistochastic_PPT_index_diamond_far (k : ℕ) (ε : ℝ) (ep : 0<ε) (e2 : ε≤2) :
    ∃ K : Type, ∃ f : Fintype K, ∃ d : DecidableEq K,
    ∃ T : Mat K→ₗ[ℂ]Mat K,
    T 1=1 ∧ (∀ Z,(T Z).trace=Z.trace) ∧ (J T).PosDef ∧ RationalPPTLink (J T) ∧
      (∀ n, productSeparable (J (iterPositive T n)) ↔ k<n) ∧
      ∀ F : Mat K→ₗ[ℂ]Mat K, (∀ Z,(F Z).trace=Z.trace) → productSeparable (J F) →
        ¬ProjectiveDiamondLE (iterPositive T k-F) (2-ε) := by
  obtain ⟨A,f,d,G,gu,gt,gp,gr,index,_⟩ := exact_rational_bistochastic_PPT_index_near_depolarization k 1 (by norm_num)
  letI := f
  letI := d
  have gn : ¬productSeparable (J (iterPositive G k)) := fun s => (lt_irrefl k) ((index k).mp s)
  letI : Nonempty A := by
    by_cases h : Nonempty A
    · exact h
    · letI : IsEmpty A := not_nonempty_iff.mp h
      exact False.elim (gn (by
        have e : J (iterPositive G k)=0 := by ext p; exact (IsEmpty.false p.1).elim
        rw [e]
        exact productSeparable_zero))
  have gkn : ¬productSeparable (probeChoiState (iterPositive G k)) :=
    gn ∘ (productSeparable_probeChoi_iff _).mp
  have gkpos : (J (iterPositive G k)).PosSemidef := by
    rw [←mapPower0_succ]
    exact mapPower0_choi_psd _ gp.posSemidef _
  have gtiter (n : ℕ) : ∀ X,(iterPositive G n X).trace=X.trace := by
    rw [←mapPower0_succ]
    exact (mapPower0_unital_tp G gu gt _).2
  obtain ⟨N,hN⟩ := probe_tensor_channel_diamond_amplification _ gkpos (gtiter k) gkn ε ep e2
  let M := N+1
  let K := trialTower A M
  let T := probeTensorChannel G M
  have its (n : ℕ) : probeTensorChannel (iterPositive G n) M=iterPositive T n := by
    rw [←mapPower0_succ,probeTensorChannel_mapPower,mapPower0_succ]
  refine ⟨K,inferInstance,inferInstance,T,probeTensorChannel_unital _ gu _,probeTensorChannel_tp _ gt _,?_,?_,?_,?_⟩
  · rw [show T=probeTensorChannel G M from rfl,probeTensorChannel,choi_mapFromChoi]
    exact trialPower_strict _ gp _
  · rw [show T=probeTensorChannel G M from rfl,probeTensorChannel,choi_mapFromChoi]
    exact trialPower_rationalPPT _ gr _
  · intro n
    rw [←its n,←productSeparable_probeChoi_iff,probeTensorChannel_normalized]
    have t : (probeChoiState (iterPositive G n)).trace=1 := by
      have h := probeChoi_state_trace _ (gtiter n)
      have hp : (probeChoiState (iterPositive G n)).PosSemidef := by
        apply LeanSuite.GlueV10.real_smul_psd _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [←mapPower0_succ]
        exact mapPower0_choi_psd _ gp.posSemidef _
      have im : star (probeChoiState (iterPositive G n)).trace=(probeChoiState (iterPositive G n)).trace := by
        rw [←Matrix.trace_conjTranspose,hp.isHermitian.eq]
      apply Complex.ext <;> simp [h,Complex.conj_eq_iff_im.mp im]
    exact (trialPower_normalized_separable_iff _ t N).trans ((productSeparable_probeChoi_iff _).trans (index n))
  · intro F fp fs
    rw [←its k]
    exact hN M (by dsimp [M]; omega) F fp fs

#print axioms exact_bistochastic_PPT_index_diamond_far
end
end LeanSuite.PPTSlot
