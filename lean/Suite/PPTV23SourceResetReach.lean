import Suite.PPTV23SourceReversibleExit
import Suite.PPTV23ReversibleResetReach

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {n leaves : ℕ}
local notation "W" => sourceWalkVertex n leaves

theorem sourceWalk_resetPath_from_main (δ μ ν c : ℝ)
    (hd : 0<δ) (hm : 0<μ) (hc : 0<c) (hL : 0<leaves) (i j : Fin (n+1)) :
    let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
    let a := cleanUniformizedRate q sourceWalkIsReset c
    let b := resetUniformizedRate q sourceWalkIsReset c
    ∃ k,ScalarResetPath a b (.inl i) k (.inl j) := by
  dsimp only
  let q := sourceWalkRate (n:=n) (leaves:=leaves) δ μ ν
  let a := cleanUniformizedRate q sourceWalkIsReset c
  let b := resetUniformizedRate q sourceWalkIsReset c
  let leaf : W := .inr (i,⟨0,hL⟩)
  have a1 : 0<b (.inl i) leaf := by
    simpa [b,q,leaf,resetUniformizedRate,sourceWalkIsReset,sourceWalkRate] using div_pos hm hc
  have a2 : 0<a leaf (.inl i)+b leaf (.inl i) := by
    dsimp only [a,b]
    rw [uniformized_rate_partition]
    simpa [q,leaf,sourceWalkRate] using div_pos hm hc
  have path0 : ScalarResetPath a b (.inl i) 2 (.inl i) :=
    ScalarResetPath.step (ScalarResetPath.reset ScalarCleanPath.nil a1) a2
  have forward (u v : Fin (n+1)) (adj : sourcePathAdjacent u v) :
      0<a (.inl u) (.inl v)+b (.inl u) (.inl v) := by
    have ne : u≠v := by
      rintro rfl
      rcases adj with z|z <;> omega
    dsimp only [a,b]
    rw [uniformized_rate_partition]
    simpa [q,sourceWalkRate,adj,ne] using div_pos hd hc
  have down (j' : Fin (n+1)) (jL : j'.val ≤ i.val) :
      ∃ k,ScalarResetPath a b (.inl i) k (.inl j') := by
    have e : ∀ m ≤ i.val,∀ x : Fin (n+1),x.val+m=i.val →
        ∃ k,ScalarResetPath a b (.inl i) k (.inl x) := by
      intro m
      induction m with
      | zero =>
        intro _ x hx
        have ex : x=i := Fin.ext (by omega)
        subst x
        exact ⟨2,path0⟩
      | succ m ih =>
        intro h x hx
        let x' : Fin (n+1) := ⟨x.val+1,by have k := i.isLt; omega⟩
        have xe : x'.val+m=i.val := by dsimp [x']; omega
        obtain ⟨k,p⟩ := ih (by omega) x' xe
        exact ⟨k+1,ScalarResetPath.step p (forward x' x (Or.inr rfl))⟩
    exact e (i.val-j'.val) (by omega) j' (by omega)
  obtain ⟨l,p0⟩ := down 0 (by simp)
  have up : ∀ m,∀ x : Fin (n+1),m=x.val →
      ∃ k,ScalarResetPath a b (.inl i) k (.inl x) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have ex : x=0 := Fin.ext hx.symm
      subst x
      exact ⟨l,p0⟩
    | succ m ih =>
      intro x hx
      let y : Fin (n+1) := ⟨m,by have h := x.isLt; omega⟩
      obtain ⟨k,p⟩ := ih y rfl
      exact ⟨k+1,ScalarResetPath.step p (forward y x (Or.inl hx))⟩
  exact up j.val j rfl

#print axioms sourceWalk_resetPath_from_main
end
end LeanSuite.PPTSlot
