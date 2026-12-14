import Suite.PPTV23SourceShortStrict
import Suite.PPTV23UniformShortNumerics

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "I" => Fin (n+1)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

/-- Uniform source threshold for all short and unmarked forward blocks. The
single-excursion lower bound is deliberately conservative (one private leaf),
yet it dominates uniformly in all l<K. -/
theorem source_short_threshold_all_forward (ν : ℝ) (hn : 0≤ν) :
    ∃ H₀ : ℕ, ∀ H : ℕ,H₀≤H → 4≤H → ν+2≤4*(H:ℝ) →
    ∀ (δ d : ℝ),0<δ → δ≤1/(2^(2*H+3)*((2*H).factorial:ℝ)) →
    ∀ (F R : L),F 1=1 → R 1=1 → (∀ X,(F X).trace=X.trace) → (∀ X,(R X).trace=X.trace) →
    ((J F).PosSemidef ∧ (ptWord (J F)).PosSemidef) →
    ((J R).PosSemidef ∧ (ptWord (J R)).PosSemidef) →
    ∀ (i j : I) (l : ℕ),i.val+l=j.val → l<2*H →
      (∀ r : I,i.val<r.val → r.val≤j.val → ¬(2*H)∣r.val) →
    let K := 2*H
    let leaves := K^6
    let μ : ℝ := 2/(K:ℝ)^5
    let c : ℝ := 2*(K:ℝ)+2*δ
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
    (ptWord (J (reversibleReadout q G d 1 (.inl i) (.inl j)))).PosDef := by
  obtain ⟨H₀,big⟩ := uniform_short_numeric_threshold (2*(Fintype.card A:ℝ))
  refine ⟨H₀,fun H hH h4 hv δ d hd sd F R fu ru ft rt fp rp i j l dist hl nm => ?_⟩
  dsimp only
  let K := 2*H
  let leaves := K^6
  let μ : ℝ := 2/(K:ℝ)^5
  let c : ℝ := 2*(K:ℝ)+2*δ
  have k0 : 0<K := by dsimp [K]; omega
  have kp : 0<(K:ℝ) := by exact_mod_cast k0
  have mu0 : 0<μ := by dsimp [μ]; positivity
  have mu2 : μ≤2 := by
    dsimp [μ]
    have hh : (1:ℝ)≤K := by exact_mod_cast k0
    exact (div_le_iff₀ (by positivity)).2 (by have v := one_le_pow₀ hh (n:=5); linarith)
  have leaf : 0<leaves := by dsimp [leaves]; positivity
  have c0 : 0<c := by dsimp [c]; positivity
  have eq : c=2*δ+(leaves:ℝ)*μ := by
    dsimp [c,leaves,μ]
    push_cast
    field_simp
    ring
  have cv : μ+ν≤c := by
    dsimp [c,K]
    push_cast
    linarith
  obtain ⟨small,smallTail⟩ := sufficiently_small_ordinary_tail K l (by omega) δ hd sd
  have ratio := big H l hH h4 hl δ hd.le
  dsimp only at ratio
  have ratio2 : 2*(Fintype.card A:ℝ)/(l.factorial:ℝ) < μ^2*(c-μ)^H/((H+2+l).factorial:ℝ) := by
    exact ratio
  exact sourceWalk_short_forward_strict_of_explicit_ratio K F R fu ru ft rt fp rp δ μ ν d c hd mu0 hn c0
    leaf eq cv i j l H dist nm small smallTail ratio2

#print axioms source_short_threshold_all_forward
end
end LeanSuite.PPTSlot
