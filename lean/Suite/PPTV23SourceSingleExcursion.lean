import Suite.PPTV23SourceResetReach
import Suite.PPTV23UniformizationFactors

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem resetMass_extend_lower (a b : I→I→ℝ) (ap : ∀ i j,0≤a i j) (bp : ∀ i j,0≤b i j)
    (n : ℕ) (i k j : I) :
    (a k j+b k j)*resetPathMass a b n i k≤resetPathMass a b (n+1) i j := by
  rw [resetPathMass]
  apply le_trans (le_add_of_nonneg_right (mul_nonneg (bp k j) (resetPathMass_nonneg a b ap bp n i k).1))
  exact Finset.single_le_sum (f := fun z => (a z j+b z j)*resetPathMass a b n i z+b z j*pathMass a n i z)
    (fun z _ => add_nonneg
      (mul_nonneg (add_nonneg (ap z j) (bp z j)) (resetPathMass_nonneg a b ap bp n i z).2)
      (mul_nonneg (bp z j) (resetPathMass_nonneg a b ap bp n i z).1)) (Finset.mem_univ k)

theorem resetMass_first_lower (a b : I→I→ℝ) (ap : ∀ i j,0≤a i j) (bp : ∀ i j,0≤b i j)
    (i j : I) : b i j≤resetPathMass a b 1 i j := by
  rw [resetPathMass]
  simp [resetPathMass,pathMass,mul_ite]

variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

theorem source_single_excursion_mass_lower (δ μ ν c : ℝ)
    (hd : 0≤δ) (hm : 0≤μ) (hn : 0≤ν) (hc : 0<c) (hL : 0<leaves)
    (hu : ∀ i : W,sourceExitRate (sourceWalkRate δ μ ν) i≤c)
    (s l : ℕ) (i j : Fin (n+1)) (dist : i.val+l=j.val) :
    let q : W→W→ℝ := sourceWalkRate δ μ ν
    let a := cleanUniformizedRate q sourceWalkIsReset c
    let b := resetUniformizedRate q sourceWalkIsReset c
    (μ/c)^2*(1-μ/c)^s*(δ/c)^l≤resetPathMass a b (s+2+l) (.inl i) (.inl j) := by
  dsimp only
  let q : W→W→ℝ := sourceWalkRate δ μ ν
  let a := cleanUniformizedRate q sourceWalkIsReset c
  let b := resetUniformizedRate q sourceWalkIsReset c
  let leaf : W := .inr (i,⟨0,hL⟩)
  have qp (i j : W) : 0≤q i j := sourceWalkRate_nonneg δ μ ν hd hm hn i j
  have frac (i j : W) : 0≤q i j/c := div_nonneg (qp i j) hc.le
  have hold (i : W) : 0≤1-sourceExitRate q i/c := sub_nonneg.mpr ((div_le_one hc).mpr (hu i))
  have ap (i j : W) : 0≤a i j := by
    unfold a cleanUniformizedRate
    apply add_nonneg <;> split <;> first | exact le_rfl | exact frac _ _ | exact hold _
  have bp (i j : W) : 0≤b i j := by
    unfold b resetUniformizedRate
    split <;> first | exact le_rfl | exact frac _ _
  have first : b (.inl i) leaf=μ/c := by simp [b,q,leaf,resetUniformizedRate,sourceWalkIsReset,sourceWalkRate]
  have stayed : a leaf leaf+b leaf leaf=1-μ/c := by
    dsimp only [a,b]
    rw [uniformized_rate_partition]
    simp [q,leaf,sourceWalkRate,sourceWalk_leaf_exit,add_div]
    ring
  have hst : 0≤1-μ/c := stayed ▸ add_nonneg (ap leaf leaf) (bp leaf leaf)
  have exited : a leaf (.inl i)+b leaf (.inl i)=μ/c := by
    dsimp only [a,b]
    rw [uniformized_rate_partition]
    simp [q,leaf,sourceWalkRate]
  have leave : (μ/c)^2*(1-μ/c)^s≤resetPathMass a b (s+2) (.inl i) (.inl i) := by
    have lo (s : ℕ) : (1-μ/c)^s*(μ/c)≤resetPathMass a b (s+1) (.inl i) leaf := by
      induction s with
      | zero => simpa [first] using resetMass_first_lower a b ap bp (.inl i) leaf
      | succ s ih =>
        calc
          _ = (1-μ/c)*((1-μ/c)^s*(μ/c)) := by rw [pow_succ']; ring
          _ ≤ (1-μ/c)*resetPathMass a b (s+1) (.inl i) leaf := mul_le_mul_of_nonneg_left ih hst
          _ ≤ _ := by rw [←stayed]; exact resetMass_extend_lower a b ap bp (s+1) (.inl i) leaf leaf
    calc
      _ = (μ/c)*((1-μ/c)^s*(μ/c)) := by ring
      _ ≤ (μ/c)*resetPathMass a b (s+1) (.inl i) leaf := mul_le_mul_of_nonneg_left (lo s) (div_nonneg hm hc.le)
      _ ≤ _ := by rw [←exited]; exact resetMass_extend_lower a b ap bp (s+1) (.inl i) leaf (.inl i)
  induction l generalizing j with
  | zero =>
    have e : i=j := Fin.ext (by omega)
    subst j
    simpa using leave
  | succ l ih =>
    let k : Fin (n+1) := ⟨i.val+l,by have z := j.isLt; omega⟩
    have e : k.val+1=j.val := by dsimp [k]; omega
    have ne : k≠j := fun eq => by rw [eq] at e; omega
    have hop : a (.inl k) (.inl j)+b (.inl k) (.inl j)=δ/c := by
      dsimp only [a,b]
      rw [uniformized_rate_partition]
      simp [q,sourceWalkRate,ne,show sourcePathAdjacent k j from Or.inl e]
    calc
      _ = (δ/c)*((μ/c)^2*(1-μ/c)^s*(δ/c)^l) := by rw [pow_succ']; ring
      _ ≤ (δ/c)*resetPathMass a b (s+2+l) (.inl i) (.inl k) :=
        mul_le_mul_of_nonneg_left (ih k rfl) (div_nonneg hd hc.le)
      _ ≤ _ := by rw [←hop]; exact resetMass_extend_lower a b ap bp (s+2+l) (.inl i) (.inl k) (.inl j)

#print axioms source_single_excursion_mass_lower
end
end LeanSuite.PPTSlot
