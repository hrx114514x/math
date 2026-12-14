import Suite.PPTV23SourceLeadingConvolution
import Suite.PPTV23SourceLocalGenerating
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves
local notation "I" => Fin (n+1)
local notation "B₀" => (sourceSiteReturnKernel (n:=n) (leaves:=leaves))
local notation "B₁" => (sourceRarePathKernel (n:=n) (leaves:=leaves))
local notation "Fwd" => (forwardPart B₁ sourceWalkSiteNat)

def sourceLeadingGenTerm (μ z : ℝ) (j : I) (s : ℕ) : ℝ :=
  z^s*coefficientMatrix (B₀ μ) Fwd j.val s (.inl 0) (.inl j)

theorem sourceLeadingGenTerm_nonneg (μ z : ℝ) (hm : 0≤μ) (hl : 0<leaves) (z0 : 0≤z) (j : I) (s : ℕ) :
    0≤sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z j s := by
  apply mul_nonneg (pow_nonneg z0 _)
  apply pathCoefficient_nonneg _ _ _ _ _ _
  · exact sourceSiteReturnKernel_nonneg μ hm hl
  · intro u v
    unfold forwardPart
    split
    · exact sourceRarePathKernel_nonneg u v
    · exact le_rfl

theorem sourceLeadingGen_zero (μ z : ℝ) (s : ℕ) :
    sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z (0:I) s = sourceLocalGenTerm (n:=n) (leaves:=leaves) μ z 0 s := by
  unfold sourceLeadingGenTerm sourceLocalGenTerm
  change z^s*coefficientMatrix (B₀ μ) Fwd 0 s (.inl 0) (.inl 0)=_
  rw [coefficientMatrix_pure_ordinary,←pathMass_actual_matrix]

theorem sourceLeadingGen_succ (μ z : ℝ) (k j : I) (hop : k.val+1=j.val) (s : ℕ) :
    sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z j s =
      ∑ h∈Finset.range (s+1),sourceLocalGenTerm (n:=n) (leaves:=leaves) μ z j h *
        sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z k (s-h) := by
  unfold sourceLeadingGenTerm sourceLocalGenTerm
  rw [←hop,source_leading_forward_convolution μ (.inl 0) k j hop k.val s,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hb := Finset.mem_range.mp hh
  have eq : s=h+(s-h) := by omega
  conv_lhs => rw [show z^s=z^h*z^(s-h) by rw [←pow_add,←eq]]
  ring

theorem sourceLeadingGen_le (μ z : ℝ) (hm : 0≤μ) (hl : 0<leaves) (z0 : 0≤z)
    (h : (leaves:ℝ)*μ*z<1) (j : I) :
    Summable (sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z j) ∧
    (∑' s,sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z j s) ≤
      (1+((leaves:ℝ)*μ)*μ*z^2/(1-(leaves:ℝ)*μ*z))^(j.val+1) := by
  let bound := 1+((leaves:ℝ)*μ)*μ*z^2/(1-(leaves:ℝ)*μ*z)
  have b0 : 0≤bound := by
    unfold bound
    have t : 0<1-(leaves:ℝ)*μ*z := sub_pos.mpr h
    positivity
  let G := sourceLeadingGenTerm (n:=n) (leaves:=leaves) μ z
  let Wg := sourceLocalGenTerm (n:=n) (leaves:=leaves) μ z
  have gps (j : I) (s : ℕ) := sourceLeadingGenTerm_nonneg μ z hm hl z0 j s
  have localp (i : I) (s : ℕ) : 0≤Wg i s := by
    exact mul_nonneg (pow_nonneg z0 _) (resetPathMass_nonneg (B₀ μ) (fun _ _ => 0)
      (sourceSiteReturnKernel_nonneg μ hm hl) (by simp) s (.inl i) (.inl i)).1
  have rec : ∀ v,∀ j : I,v=j.val → Summable (G j) ∧ (∑' s,G j s)≤bound^(v+1) := by
    intro v
    induction v with
    | zero =>
      intro j he
      have e : j=0 := Fin.ext he.symm
      subst j
      have eg : G 0=Wg 0 := funext (sourceLeadingGen_zero μ z)
      rw [eg]
      simpa [Wg,bound] using sourceLocalGen_le μ z hm hl z0 h (0:I)
    | succ v ih =>
      intro j hj
      let k : I := ⟨v,by have e := j.isLt; omega⟩
      obtain ⟨sm,bm⟩ := ih k rfl
      obtain ⟨sl,bl⟩ := sourceLocalGen_le μ z hm hl z0 h j
      have gh : Summable (fun s=>‖G k s‖) := by
        have e : (fun s=>‖G k s‖)=G k := by
          funext s
          exact Real.norm_of_nonneg (gps k s)
        rwa [e]
      have lh : Summable (fun s=>‖Wg j s‖) := by
        have e : (fun s=>‖Wg j s‖)=Wg j := by
          funext s
          exact Real.norm_of_nonneg (localp j s)
        rwa [e]
      have hh := hasSum_sum_range_mul_of_summable_norm lh gh
      have Eq : (fun s => ∑ a∈Finset.range (s+1),Wg j a*G k (s-a))=G j :=
        funext fun s => (sourceLeadingGen_succ μ z k j hj s).symm
      rw [Eq] at hh
      refine ⟨hh.summable,?_⟩
      rw [hh.tsum_eq,pow_succ']
      exact mul_le_mul bl bm (tsum_nonneg (gps k)) b0
  exact rec j.val j rfl

#print axioms sourceLeadingGen_le
end
end LeanSuite.PPTSlot
