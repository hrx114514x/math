import Suite.PPTV24ProbeTensorInvariants
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
local notation "C" => Matrix (A×B) (A×B) ℂ

def trialTower_const {D : Type} (d : D) : (n : ℕ) → trialTower D n
  | 0 => ()
  | n+1 => (d,trialTower_const d n)

theorem trialPower_repeated_diag (X : C) (q : A×B) (n : ℕ) :
    trialPower X n (trialTower_const q.1 n,trialTower_const q.2 n)
      (trialTower_const q.1 n,trialTower_const q.2 n)=X q q^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change X q q*trialPower X n (trialTower_const q.1 n,trialTower_const q.2 n)
      (trialTower_const q.1 n,trialTower_const q.2 n)=_
    rw [ih,pow_succ']

theorem trialPower_pos_from_diagonal_iff (X : C) (q : A×B) (c : ℝ) (c0 : 0<c)
    (h : X q q=(c:ℂ)) (n : ℕ) :
    (trialPower X (n+1)).PosSemidef ↔ X.PosSemidef := by
  refine ⟨fun p => ?_,fun p => trialPower_pos _ p _⟩
  let e (i : A×B) : trialTower A (n+1)×trialTower B (n+1) :=
    ((i.1,trialTower_const q.1 n),(i.2,trialTower_const q.2 n))
  have z := p.submatrix e
  have m : (trialPower X (n+1)).submatrix e e=((c^n:ℝ):ℂ)•X := by
    ext i j
    change X i j*trialPower X n (trialTower_const q.1 n,trialTower_const q.2 n)
      (trialTower_const q.1 n,trialTower_const q.2 n)=((c^n:ℝ):ℂ)*X i j
    rw [trialPower_repeated_diag,h,Complex.ofReal_pow,mul_comm]
  rw [m] at z
  have cn : c^n≠0 := pow_ne_zero _ c0.ne'
  have s := LeanSuite.GlueV10.real_smul_psd (c^n)⁻¹ (inv_nonneg.mpr (pow_nonneg c0.le _)) z
  have eq : ((((c^n)⁻¹:ℝ):ℂ)•(((c^n:ℝ):ℂ)•X))=X := by
    change ((c^n)⁻¹:ℝ)•((c^n:ℝ)•X)=X
    rw [smul_smul,inv_mul_cancel₀ cn,one_smul]
  rwa [eq] at s

theorem probeTensorChannel_PPT_iff
    (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (pg : (PPTChoi.choi G).PosSemidef) (tg : ∀ X,(G X).trace=X.trace) (n : ℕ) :
    (ptWord (PPTChoi.choi (probeTensorChannel G (n+1)))).PosSemidef ↔
      (ptWord (PPTChoi.choi G)).PosSemidef := by
  have tr : 0<(PPTChoi.choi G).trace.re := by
    rw [← link_input_marginal_trace,probeChoi_marginal G tg]
    simpa using (show (0:ℝ)<Fintype.card A by exact_mod_cast (Fintype.card_pos : 0<Fintype.card A))
  have h : ∃ q,0<(PPTChoi.choi G q q).re := by
    by_contra! z
    have sum := Finset.sum_nonpos (s:=Finset.univ) (fun q _ => z q)
    exact (not_le_of_gt tr) (by simpa [Matrix.trace,Matrix.diag_apply,Complex.re_sum] using sum)
  obtain ⟨q,hq⟩ := h
  have im : star (PPTChoi.choi G q q)=PPTChoi.choi G q q := congrFun (congrFun pg.1 q) q
  have dia : ptWord (PPTChoi.choi G) q q=((PPTChoi.choi G q q).re:ℂ) := by
    change PPTChoi.choi G q q=_
    apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp im]
  rw [probeTensorChannel,choi_mapFromChoi,trialPower_ptWord_comm]
  exact trialPower_pos_from_diagonal_iff _ q _ hq dia n

#print axioms probeTensorChannel_PPT_iff
end
end LeanSuite.PPTSlot
