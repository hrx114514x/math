import Suite.PPTV23SourceLocalReturnBound
import Mathlib.Analysis.SpecificLimits.Normed

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "B₀" => (sourceSiteReturnKernel (n:=n) (leaves:=leaves))

def sourceLocalGenTerm (μ z : ℝ) (i : I) (s : ℕ) : ℝ :=
  z^s*pathMass (B₀ μ) s (.inl i) (.inl i)

lemma geometric_with_initial (a r : ℝ) (r0 : 0≤r) (r1 : r<1) :
    HasSum (fun n : ℕ => match n with | 0 => 1 | 1 => 0 | s+2 => a*r^s)
      (1+a/(1-r)) := by
  let f : ℕ→ℝ := fun n => match n with | 0 => 1 | 1 => 0 | s+2 => a*r^s
  have rabs : |r|<1 := by simpa [abs_of_nonneg r0] using r1
  have h := (hasSum_geometric_of_abs_lt_one rabs).mul_left a
  have J : HasSum (fun n=>f (n+2)) (a/(1-r)) := by
    convert h using 1
  have Q := (hasSum_nat_add_iff (f:=f) 2).mp J
  simpa [Finset.sum_range_succ,f,add_comm] using Q

theorem sourceLocalGen_le (μ z : ℝ) (hm : 0≤μ) (hl : 0<leaves) (z0 : 0≤z)
    (h : (leaves:ℝ)*μ*z<1) (i : I) :
    Summable (sourceLocalGenTerm (leaves:=leaves) μ z i) ∧
    (∑' s,sourceLocalGenTerm (leaves:=leaves) μ z i s)≤
      1+((leaves:ℝ)*μ)*μ*z^2/(1-(leaves:ℝ)*μ*z) := by
  let lam : ℝ := (leaves:ℝ)*μ
  let a := lam*μ*z^2
  let r := lam*z
  let upper : ℕ→ℝ := fun n => match n with | 0 => 1 | 1 => 0 | s+2 => a*r^s
  have um : HasSum upper (1+a/(1-r)) := geometric_with_initial a r (by positivity) h
  have bp (s : ℕ) : sourceLocalGenTerm (leaves:=leaves) μ z i s≤upper s := by
    cases s with
    | zero => simp [sourceLocalGenTerm,upper,pathMass]
    | succ s =>
      cases s with
      | zero => simp [sourceLocalGenTerm,upper,(sourceReturn_local_initial (leaves:=leaves) μ i).2]
      | succ s =>
        change z^(s+2)*pathMass (B₀ μ) (s+2) (.inl i) (.inl i)≤a*r^s
        calc
          _ ≤ z^(s+2)*(lam*μ*lam^s) := mul_le_mul_of_nonneg_left
            (sourceReturn_succ_succ_local_le μ hm hl s i) (pow_nonneg z0 _)
          _ = _ := by dsimp [a,r]; rw [pow_add,mul_pow]; ring
  have sm : Summable (sourceLocalGenTerm (leaves:=leaves) μ z i) := Summable.of_nonneg_of_le
    (fun s => mul_nonneg (pow_nonneg z0 _) (resetPathMass_nonneg (B₀ μ) (fun _ _ => 0)
      (sourceSiteReturnKernel_nonneg μ hm hl) (by simp) s (.inl i) (.inl i)).1) bp um.summable
  exact ⟨sm,(sm.tsum_le_tsum bp um.summable).trans_eq um.tsum_eq⟩

#print axioms sourceLocalGen_le
end
end LeanSuite.PPTSlot
