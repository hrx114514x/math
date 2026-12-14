import Suite.PPTV23SourceShortAnyN
import Suite.PPTV23SourceLeafStrict
import Suite.PPTV23SourceLeafSelfStrict
import Suite.PPTV23ReversibleReadoutReverse

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem source_all_blocks_timeOne_strict (ν : ℝ) (hν : Real.log ((Fintype.card A:ℝ)+1)<ν) :
    ∃ H₀ : ℕ, ∀ H : ℕ,H₀≤H → 4≤H → ν+2≤4*(H:ℝ) →
    ∀ (δ d : ℝ),0<δ → δ≤1/(2^(2*H+3)*((2*H).factorial:ℝ)) →
    ∀ n : ℕ, ∀ (F R : L),F 1=1 → R 1=1 → (∀ X,(F X).trace=X.trace) → (∀ X,(R X).trace=X.trace) →
    ((J F).PosSemidef ∧ (ptWord (J F)).PosSemidef) →
    ((J R).PosSemidef ∧ (ptWord (J R)).PosSemidef) → hsAdjointChoi (J F)=J R →
    let K := 2*H
    let leaves := K^6
    let μ : ℝ := 2/(K:ℝ)^5
    let c : ℝ := 2*(K:ℝ)+2*δ
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
    ∀ i j,(ptWord (J (reversibleReadout q G d 1 i j))).PosDef := by
  have ν0 : 0≤ν := (Real.log_nonneg (by linarith [show 0≤(Fintype.card A:ℝ) by positivity])).trans hν.le
  obtain ⟨H₀,sh⟩ := source_short_threshold_all_forward_any_n (A:=A) ν ν0
  refine ⟨H₀,fun H hH h4 hv δ d hd sd n F R fu ru ft rt fp rp rev => ?_⟩
  dsimp only
  let K := 2*H
  let leaves := K^6
  let μ : ℝ := 2/(K:ℝ)^5
  let c : ℝ := 2*(K:ℝ)+2*δ
  let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
  let G := sourceWalkChannel (n:=n) (leaves:=leaves) K F R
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
  have qs := sourceWalkRate_symmetric (n:=n) (leaves:=leaves) δ μ ν
  have gs := sourceWalk_hs_reverse (n:=n) (leaves:=leaves) K F R rev
  have main (i j : Fin (n+1)) (h : i.val ≤ j.val) :
      (ptWord (J (reversibleReadout q G d 1 (.inl i) (.inl j)))).PosDef := by
    by_cases hh : K≤j.val-i.val
    · exact sourceWalk_far_strictPPT K k0 F R fu ru ft rt fp.1 rp.1 fp.2 rp.2 δ μ ν d c 1
        hd mu0 ν0 c0 (by norm_num) leaf (le_of_eq eq.symm) cv i j (Or.inl (by omega))
    · by_cases ex : ∃ r : Fin (n+1),i.val<r.val ∧ r.val≤j.val ∧ K∣r.val
      · obtain ⟨r,lo,hi,mk⟩ := ex
        exact sourceWalk_marked_forward_strict K r.val mk F R fu ru ft rt fp.1 rp.1 fp.2 δ μ ν d c 1
          hd mu0 ν0 c0 (by norm_num) leaf (le_of_eq eq.symm) cv i j lo hi
      · have nm : ∀ r : Fin (n+1),i.val<r.val → r.val≤j.val → ¬K∣r.val :=
          fun r lo hi mark => ex ⟨r,lo,hi,mark⟩
        exact sh H hH h4 hv δ d hd sd n F R fu ru ft rt fp rp i j (j.val-i.val) (by omega)
          (by omega) nm
  intro i j
  change (ptWord (J (reversibleReadout q G d 1 i j))).PosDef
  have off (i j : sourceWalkVertex n leaves) (ne : i≠j)
      (lf : (∃ p, i=.inr p) ∨ ∃ p, j=.inr p) := source_leaf_offDiagonal_strict K F R fu ru ft rt fp rp
    δ μ ν d c 1 hd mu0 ν0 c0 (by norm_num) leaf (le_of_eq eq.symm) cv i j ne lf
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i.val≤j.val
      · exact main i j h
      · exact reversibleReadout_strict_reverse q G d 1 qs gs _ _ (main j i (by omega))
    | inr j => exact off _ _ (by simp) (Or.inr ⟨j,rfl⟩)
  | inr i =>
    cases j with
    | inl j => exact off _ _ (by simp) (Or.inl ⟨i,rfl⟩)
    | inr j =>
      by_cases e : i=j
      · subst j
        exact source_leaf_self_strict K F R fu ru ft rt fp rp δ μ ν d c hd mu0 hν c0 (le_of_eq eq.symm) cv i
      · exact off _ _ (fun h => e (Sum.inr.inj h)) (Or.inl ⟨i,rfl⟩)

#print axioms source_all_blocks_timeOne_strict
end
end LeanSuite.PPTSlot
