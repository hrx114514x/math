import Suite.PPTV23GrowingSeedPairs
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

def growingSeed_unperturbedTop (d : B→ℂ) (z t : ℂ) (y : B→ℂ) (i : B) : ℂ :=
  (z+t*d i+d i^2)*y i

def growingSeed_unperturbedBottom (s : B→ℂ) (t : ℂ) (y : B→ℂ) : ℂ :=
  ∑ i,(t-s i)*y i

def growingSeed_linearTop (d : B→ℂ) (z t : ℂ) (y : B→ℂ)
    (ξ τ : ℂ) (η : B→ℂ) (i : B) : ℂ :=
  (z+t*d i+d i^2)*η i+(ξ+τ*d i)*y i

def growingSeed_linearBottom (s : B→ℂ) (t : ℂ) (y : B→ℂ)
    (τ : ℂ) (η : B→ℂ) : ℂ :=
  (∑ i,(t-s i)*η i)+τ*(∑ i,y i)

theorem growingSeed_exact_top_linearization (d : B→ℂ) (z t : ℂ) (y : B→ℂ)
    (l ξ τ : ℂ) (η : B→ℂ) (i : B) :
    growingSeed_unperturbedTop d (z+l*ξ) (t+l*τ) (fun j=>y j+l*η j) i =
    growingSeed_unperturbedTop d z t y i+l*growingSeed_linearTop d z t y ξ τ η i+
      l^2*(ξ+τ*d i)*η i := by
  unfold growingSeed_unperturbedTop growingSeed_linearTop
  ring

theorem growingSeed_exact_bottom_linearization (s : B→ℂ) (t : ℂ) (y : B→ℂ)
    (l τ : ℂ) (η : B→ℂ) :
    growingSeed_unperturbedBottom s (t+l*τ) (fun j=>y j+l*η j) =
    growingSeed_unperturbedBottom s t y+l*growingSeed_linearBottom s t y τ η+
      l^2*τ*(∑ i,η i) := by
  unfold growingSeed_unperturbedBottom growingSeed_linearBottom
  calc
    _ = ∑ i, ((t-s i)*y i+l*((t-s i)*η i+τ*y i)+l^2*τ*η i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum]

theorem growingSeed_singleton_linear_injective (d : B→ℝ) (dp : ∀ i,0<d i)
    (inj : Function.Injective d) (i : B) (ξ τ : ℂ) (η : B→ℂ) (ei : η i=0)
    (top : ∀ k,growingSeed_linearTop (fun i => d i) (-2*(d i:ℂ)^2) (d i) (Pi.single i 1) ξ τ η k=0)
    (bottom : growingSeed_linearBottom (fun i => d i) (d i) (Pi.single i 1) τ η=0) :
    ξ=0 ∧ τ=0 ∧ η=0 := by
  have hη : η=0 := by
    ext k
    by_cases h : k=i
    · simpa [h] using ei
    have hh := top k
    simp only [growingSeed_linearTop,Pi.single_eq_of_ne h,Pi.zero_apply,mul_zero,add_zero] at hh
    have p : (-2*(d i:ℂ)^2+(d i:ℂ)*(d k:ℂ)+(d k:ℂ)^2)=
        ((d k:ℂ)-d i)*((d k:ℂ)+2*d i) := by ring
    rw [p] at hh
    have nz : ((d k:ℂ)-d i)≠0 := by
      rw [←Complex.ofReal_sub]
      exact_mod_cast sub_ne_zero.mpr (fun e => h (inj e))
    have nz' : ((d k:ℂ)+2*d i)≠0 := by
      have a : (d k+2*d i)≠0 := by linarith [dp k,dp i]
      exact_mod_cast a
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero nz nz')
  have t : τ=0 := by simpa [growingSeed_linearBottom,hη] using bottom
  have q : ξ=0 := by simpa [growingSeed_linearTop,hη,t] using top i
  exact ⟨q,t,hη⟩

theorem growingSeed_pair_linear_injective (d : B→ℝ) (dp : ∀ i,0<d i)
    (inj : Function.Injective d) (i j : B) (ij : i≠j) (ξ τ : ℂ) (η : B→ℂ) (ei : η i=0) :
    let t : ℂ := -((d i:ℂ)+(d j:ℂ))
    let z : ℂ := (d i:ℂ)*(d j:ℂ)
    let y : B→ℂ := Pi.single i (t-(d j:ℂ))+Pi.single j (-(t-(d i:ℂ)))
    (∀ k,growingSeed_linearTop (fun i => d i) z t y ξ τ η k=0) →
    growingSeed_linearBottom (fun i => d i) t y τ η=0 →
    ξ=0 ∧ τ=0 ∧ η=0 := by
  dsimp only
  intro top bottom
  let t : ℂ := -((d i:ℂ)+(d j:ℂ))
  let y : B→ℂ := Pi.single i (t-(d j:ℂ))+Pi.single j (-(t-(d i:ℂ)))
  have fact (k : B) : (d i:ℂ)*d j+t*d k+(d k:ℂ)^2=((d k:ℂ)-d i)*((d k:ℂ)-d j) := by dsimp [t]; ring
  have h1 : (t-(d i:ℂ))≠0 := by
    dsimp [t]
    have v : -(d i+d j)-d i≠0 := by linarith [dp i,dp j]
    exact_mod_cast v
  have h2 : (t-(d j:ℂ))≠0 := by
    dsimp [t]
    have v : -(d i+d j)-d j≠0 := by linarith [dp i,dp j]
    exact_mod_cast v
  have g (k : B) : (((d k:ℂ)-d i)*((d k:ℂ)-d j))*η k+(ξ+τ*d k)*y k=0 := by
    rw [←fact]
    exact top k
  have li : ξ+τ*(d i:ℂ)=0 := by
    have a := g i
    simp [y,ij] at a
    exact a.resolve_right h2
  have lj : ξ+τ*(d j:ℂ)=0 := by
    have a := g j
    simp [y,Ne.symm ij] at a
    exact a.resolve_right (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h1)))
  have zt : τ=0 := by
    have ne : (d i:ℂ)-(d j:ℂ)≠0 := by
      rw [←Complex.ofReal_sub]
      exact_mod_cast sub_ne_zero.mpr (fun e => ij (inj e))
    have h : τ*((d i:ℂ)-(d j:ℂ))=0 := by linear_combination li-lj
    exact (mul_eq_zero.mp h).resolve_right ne
  have zξ : ξ=0 := by simpa [zt] using li
  have outside (k : B) (ki : k≠i) (kj : k≠j) : η k=0 := by
    have nk (p : B) (kp : k≠p) : (d k:ℂ)-(d p:ℂ)≠0 := by
      rw [←Complex.ofReal_sub]
      exact_mod_cast sub_ne_zero.mpr (fun e => kp (inj e))
    have q : (((d k:ℂ)-d i)*((d k:ℂ)-d j))*η k=0 := by simpa [zt,zξ] using g k
    exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (nk _ ki) (nk _ kj))
  have sum : (∑ k,(t-(d k:ℂ))*η k)=0 := by
    simpa [growingSeed_linearBottom,zt,t] using bottom
  rw [Finset.sum_eq_single j] at sum
  · have ej := (mul_eq_zero.mp sum).resolve_left h2
    refine ⟨zξ,zt,?_⟩
    ext k
    by_cases ki : k=i
    · simpa [ki] using ei
    · by_cases kj : k=j
      · simpa [kj] using ej
      · exact outside k ki kj
  · intro k _ kj
    by_cases ki : k=i
    · subst k; simp [ei]
    · simp [outside k ki kj]
  · simp

#print axioms growingSeed_singleton_linear_injective
#print axioms growingSeed_pair_linear_injective
end
end LeanSuite.PPTSlot
