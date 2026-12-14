import Suite.GlueV10Cross

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

variable {A₁ A₂ B₁ B₂ : Type}
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "S₀" => Submodule ℂ (I → ℂ)

noncomputable def unitAtNone {α : Type} : Option α → ℂ := by
  classical
  exact fun a => if a = none then 1 else 0

noncomputable def pVec : I → ℂ :=
  prodv unitAtNone unitAtNone

/-- A seed admits no partial-conjugate matched product in the two supports. -/
def noMatched (X Y : S₀) : Prop :=
  ∀ (a : Part A₁ A₂ → ℂ) (b : Part B₁ B₂ → ℂ),
    prodv a b ∈ X →
    prodv (fun k => star (a k)) b ∈ Y →
    prodv a b = 0

@[simp] theorem unitAtNone_origin {α : Type} : unitAtNone (none : Option α) = 1 := by
  classical simp [unitAtNone]
@[simp] theorem unitAtNone_else {α : Type} (k : Option α) (hk : k ≠ none) :
    unitAtNone k = 0 := by
  classical simp [unitAtNone,hk]
@[simp] theorem unitAtNone_star {α : Type} (k : Option α) :
    star (unitAtNone k) = unitAtNone k := by
  classical by_cases h : k = none <;> simp [h]
@[simp] theorem pVec_origin : (pVec : I → ℂ) p = 1 := by
  simp [pVec,prodv]
@[simp] theorem pVec_else (x : I) (hx : x ≠ p) : pVec x = 0 := by
  rcases x with ⟨a,b⟩
  by_cases h : a = none
  · subst a
    have h' : b ≠ none := fun j => hx (Prod.ext rfl j)
    simp [pVec,prodv,h']
  · simp [pVec,prodv,h]

theorem amend_root {X : S₀} {u v : I → ℂ}
    (hu : u ∈ X) (hp : pVec ∈ X) (he : ∀ x ≠ p, u x = v x) :
    v ∈ X := by
  have hv : v = u + (v p-u p) • pVec := by
    ext x
    by_cases hx : x = p
    · subst x
      change v p = u p + (v p-u p) * pVec p
      rw [pVec_origin,mul_one]; ring
    · change v x = u x + (v p-u p) * pVec x
      rw [pVec_else x hx,mul_zero,add_zero,he x hx]
  rw [hv]
  exact X.add_mem hu (X.smul_mem _ hp)

/-- For general finite-dimensional rectangles after their one-line normalization:
the no-matched-product condition at the first seed removes every private
cross entry in *either* orientation. No block diagonal perturbation needs
to be assumed. The same statement works with infinite coordinate sets as
it uses only the supplied algebraic column supports. -/
theorem no_private_cross {Z : M₀} (hZ : Z.IsHermitian)
    {U V Y W X : S₀} (hUX : U ≤ X) (hp : pVec ∈ X) (hm : noMatched X Y)
    (hU : supported false U) (hV : supported true V)
    (hY : supported false Y) (hW : supported true W)
    (hz : ∀ j, column Z j ∈ U ⊔ V) (ht : ∀ j, column (aft Z) j ∈ Y ⊔ W)
    (x y : I) (hx : priv false x) (hy : priv true y) :
    Z x y = 0 ∧ aft Z x y = 0 := by
  classical
  have htZ : (aft Z).IsHermitian := aft_herm hZ
  have htz : ∀ j, column (aft (aft Z)) j ∈ U ⊔ V := by simpa only [aft_invol] using hz
  have compatible (j : I) (hj : priv false j) :
      aft Z j y = (if j.1 = none ∧ y.1 = none then Z j y
        else if j.2 = none ∧ y.2 = none then star (Z j y) else 0) := by
    split_ifs with h h'
    · rcases j with ⟨a,b⟩; rcases y with ⟨c,d⟩
      change a = none ∧ c = none at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · rcases j with ⟨a,b⟩; rcases y with ⟨c,d⟩
      change b = none ∧ d = none at h'
      obtain ⟨rfl,rfl⟩ := h'
      exact (congrFun (congrFun hZ (c,none)) (a,none)).symm
    · by_contra! hc
      exact (cross_only_axes htZ hU hV htz hj hy hc).elim h h'
  suffices hh : Z x y = 0 by simp [compatible x hx,hh]
  by_contra! hc
  obtain ⟨u,hu,hue⟩ := summand_eq_on_private hV (hz y)
  obtain ⟨v,hv,hve⟩ := summand_eq_on_private hW (ht y)
  simp only [column] at hue hve
  have huX : u ∈ X := hUX hu
  have hu0 : u x ≠ 0 := by rw [hue x hx]; exact hc
  obtain h | h := cross_only_axes hZ hY hW ht hx hy hc
  · have uy (j : I) (hj : j.1 ≠ none) : u j = 0 := by
      by_cases hJ : rect false j
      · have jp : j ≠ p := fun eq => hj (congrArg Prod.fst eq)
        rw [hue j ⟨hJ,jp⟩]
        by_contra! hh
        have hy₂ : y.2 ≠ none := fun eq => hy.2 (Prod.ext h.2 eq)
        exact (cross_only_axes hZ hY hW ht ⟨hJ,jp⟩ hy hh).elim
          (fun q => hj q.1) (fun q => hy₂ q.2)
      · exact hU _ hu _ hJ
    have vy (j : I) (hj : j.1 ≠ none) : v j = 0 := by
      by_cases hJ : rect false j
      · have jp : j ≠ p := fun eq => hj (congrArg Prod.fst eq)
        rw [hve j ⟨hJ,jp⟩, compatible j ⟨hJ,jp⟩]
        have hy₂ : y.2 ≠ none := fun eq => hy.2 (Prod.ext h.2 eq)
        simp [hj,hy₂]
      · exact hY _ hv _ hJ
    have matchline (b : Part B₁ B₂) (hb : b ≠ none) : u (none,b) = v (none,b) := by
      by_cases hJ : rect false ((none,b) : I)
      · have jp : ((none,b) : I) ≠ p := fun eq => hb (congrArg Prod.snd eq)
        rw [hue _ ⟨hJ,jp⟩,hve _ ⟨hJ,jp⟩,compatible _ ⟨hJ,jp⟩]
        simp [h.2]
      · rw [hU _ hu _ hJ,hY _ hv _ hJ]
    let b (j : Part B₁ B₂) := v (none,j)
    have ev : prodv unitAtNone b = v := by
      ext j; rcases j with ⟨a,j⟩
      by_cases ha : a = none
      · subst a; simp [prodv,b]
      · simp [prodv,ha,vy (a,j) ha]
    have eu : prodv unitAtNone b ∈ X := by
      refine amend_root huX hp fun j hp' => ?_
      rcases j with ⟨a,j⟩
      by_cases ha : a = none
      · subst a
        have hj : j ≠ none := fun eq => hp' (Prod.ext rfl eq)
        simpa [prodv,b] using matchline j hj
      · simp [prodv,ha,uy (a,j) ha]
    have e : (fun k : Part A₁ A₂ => star (unitAtNone k)) = unitAtNone := by ext k; simp
    have ez := hm unitAtNone b eu (by rwa [e,ev])
    exact hu0 (by
      have eq := congrFun ez x
      simpa [ev, hve x hx, compatible x hx, hue x hx,h.1,h.2] using eq)
  · have uy (j : I) (hj : j.2 ≠ none) : u j = 0 := by
      by_cases hJ : rect false j
      · have jp : j ≠ p := fun eq => hj (congrArg Prod.snd eq)
        rw [hue j ⟨hJ,jp⟩]
        by_contra! hh
        have hy₁ : y.1 ≠ none := fun eq => hy.2 (Prod.ext eq h.2)
        exact (cross_only_axes hZ hY hW ht ⟨hJ,jp⟩ hy hh).elim
          (fun q => hy₁ q.2) (fun q => hj q.1)
      · exact hU _ hu _ hJ
    have vy (j : I) (hj : j.2 ≠ none) : v j = 0 := by
      by_cases hJ : rect false j
      · have jp : j ≠ p := fun eq => hj (congrArg Prod.snd eq)
        rw [hve j ⟨hJ,jp⟩, compatible j ⟨hJ,jp⟩]
        have hy₁ : y.1 ≠ none := fun eq => hy.2 (Prod.ext eq h.2)
        simp [hj,hy₁]
      · exact hY _ hv _ hJ
    have matchline (a : Part A₁ A₂) (ha : a ≠ none) : star (u (a,none)) = v (a,none) := by
      by_cases hJ : rect false ((a,none) : I)
      · have jp : ((a,none) : I) ≠ p := fun eq => ha (congrArg Prod.fst eq)
        rw [hue _ ⟨hJ,jp⟩,hve _ ⟨hJ,jp⟩,compatible _ ⟨hJ,jp⟩]
        simp [h.2,ha]
      · rw [hU _ hu _ hJ,hY _ hv _ hJ,star_zero]
    let a (j : Part A₁ A₂) := star (v (j,none))
    have ev : prodv (fun k => star (a k)) unitAtNone = v := by
      ext j; rcases j with ⟨j,b⟩
      by_cases hb : b = none
      · subst b; simp [prodv,a]
      · simp [prodv,hb,vy (j,b) hb]
    have eu : prodv a unitAtNone ∈ X := by
      refine amend_root huX hp fun j hp' => ?_
      rcases j with ⟨j,b⟩
      by_cases hb : b = none
      · subst b
        have hj : j ≠ none := fun eq => hp' (Prod.ext eq rfl)
        simpa [prodv,a] using congrArg star (matchline j hj)
      · simp [prodv,hb,uy (j,b) hb]
    have ez := hm a unitAtNone eu (ev ▸ hv)
    exact hu0 (by
      have eq := congrFun ez x
      have x₁ : x.1 ≠ none := fun e => hx.2 (Prod.ext e h.1)
      have xeq : (x.1, (none : Part B₁ B₂)) = x := Prod.ext rfl h.1.symm
      have eq' : star (v x) = 0 := by simpa [prodv,a,h.1,xeq] using eq
      simpa [hve x hx, compatible x hx,h.1,h.2,x₁,hue x hx] using eq')

#print axioms no_private_cross
end LeanSuite.GlueV10
