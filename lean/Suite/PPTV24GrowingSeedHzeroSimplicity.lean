import Suite.PPTV24GrowingSeedLinearization
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

theorem seed_hzero_singleton_simple_general_s (d s : B→ℂ) (hd : Function.Injective d)
    (i : B) (exc : ∀ k, k≠i → s i≠-(d i+d k))
    (ξ τ : ℂ) (η : B→ℂ) (ei : η i=0)
    (top : ∀ k,growingSeed_linearTop d (-s i*d i-(d i)^2) (s i) (Pi.single i 1) ξ τ η k=0)
    (bot : growingSeed_linearBottom s (s i) (Pi.single i 1) τ η=0) :
    ξ=0 ∧ τ=0 ∧ η=0 := by
  have hη : η=0 := by
    funext k
    by_cases hk : k=i
    · simpa [hk] using ei
    have e := top k
    simp only [growingSeed_linearTop,Pi.single_eq_of_ne hk,mul_zero,add_zero] at e
    have H : -s i*d i-(d i)^2+s i*d k+(d k)^2=(d k-d i)*(s i+d i+d k) := by ring
    rw [H] at e
    have nz : d k-d i≠0 := sub_ne_zero.mpr (fun h=>hk (hd h))
    have nz' : s i+d i+d k≠0 := by
      intro zz
      exact exc k hk (by linear_combination zz)
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero nz nz')
  have ht : τ=0 := by simpa [growingSeed_linearBottom,hη] using bot
  have hξ : ξ=0 := by simpa [growingSeed_linearTop,hη,ht] using top i
  exact ⟨hξ,ht,hη⟩

theorem seed_hzero_pair_simple_general_s (d s : B→ℂ) (hd : Function.Injective d)
    (i j : B) (ij : i≠j)
    (ti : -(d i+d j)≠s i) (tj : -(d i+d j)≠s j)
    (ξ τ : ℂ) (η : B→ℂ) (ei : η i=0) :
    let t := -(d i+d j)
    let z := d i*d j
    let y : B→ℂ := Pi.single i 1+Pi.single j (-(t-s i)/(t-s j))
    (∀ k,growingSeed_linearTop d z t y ξ τ η k=0) →
    growingSeed_linearBottom s t y τ η=0 →
    ξ=0∧τ=0∧η=0 := by
  dsimp only
  intro tops bottom
  let t := -(d i+d j)
  let y : B→ℂ := Pi.single i 1+Pi.single j (-(t-s i)/(t-s j))
  have fac (k : B) : d i*d j+t*d k+(d k)^2=(d k-d i)*(d k-d j) := by dsimp [t]; ring
  have eq (k : B) : ((d k-d i)*(d k-d j))*η k+(ξ+τ*d k)*y k=0 := by
    rw [←fac]
    exact tops k
  have ti' : t-s i≠0 := sub_ne_zero.mpr ti
  have tj' : t-s j≠0 := sub_ne_zero.mpr tj
  have yn : -(t-s i)/(t-s j)≠0 := div_ne_zero (neg_ne_zero.mpr ti') tj'
  have zi : ξ+τ*d i=0 := by simpa [y,ij,Pi.single_apply] using eq i
  have zj : ξ+τ*d j=0 := by
    have e := eq j
    simp only [sub_self,mul_zero,zero_mul,zero_add] at e
    have q : y j= -(t-s i)/(t-s j) := by simp [y,Pi.single_apply,Ne.symm ij]
    rw [q] at e
    exact (mul_eq_zero.mp e).resolve_right yn
  have τ0 : τ=0 := by
    have en : τ*(d i-d j)=0 := by linear_combination zi-zj
    exact (mul_eq_zero.mp en).resolve_right (sub_ne_zero.mpr (fun h=>ij (hd h)))
  have ξ0 : ξ=0 := by simpa [τ0] using zi
  have outs (k : B) (ki : k≠i) (kj : k≠j) : η k=0 := by
    have nz (r : B) (h : k≠r) : d k-d r≠0 := sub_ne_zero.mpr (fun h'=>h (hd h'))
    exact (mul_eq_zero.mp (by simpa [τ0,ξ0] using eq k)).resolve_left (mul_ne_zero (nz i ki) (nz j kj))
  have eb : (∑ k,(t-s k)*η k)=0 := by simpa [growingSeed_linearBottom,τ0,t] using bottom
  rw [Finset.sum_eq_single j] at eb
  · have ej : η j=0 := (mul_eq_zero.mp eb).resolve_left tj'
    refine ⟨ξ0,τ0,?_⟩
    funext k
    by_cases ki : k=i
    · simpa [ki] using ei
    by_cases kj : k=j
    · simpa [kj] using ej
    exact outs k ki kj
  · intro k _ kj
    by_cases ki : k=i
    · simp [ki,ei]
    · simp [outs k ki kj]
  · simp

#print axioms seed_hzero_singleton_simple_general_s
#print axioms seed_hzero_pair_simple_general_s
end
end LeanSuite.PPTSlot
