import Suite.FranklV10MaskedFinite

namespace FranklV10MaskedFiniteZero
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedFinite
noncomputable section
variable {I J : Type*}

/-- Actual finite ledger permits empty cells exactly when their outer
probability vanishes, as happens for omitted histories. -/
theorem finite_entropy_smooth_zero
    (T : Finset J) (S : J→Finset I) (P x : J→ℝ) (m q : J→I→ℝ) {a b H : ℝ}
    (hP : ∀ j∈T,0≤P j) (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hx : ∀ j∈T,x j∈Icc (0:ℝ) 1)
    (hm : ∀ j∈T,∀ i∈S j,0≤m j i) (hq : ∀ j∈T,∀ i∈S j,0≤q j i)
    (hqm : ∀ j∈T,∀ i∈S j,q j i≤m j i) (hcell : ∀ j∈T,P j≠0 → 0<∑ i∈S j,m j i) :
    let w := fun j i => m j i/(∑ k∈S j,m j k)
    let v := fun j i => q j i/m j i
    let z := fun j => (∑ i∈S j,q j i)/(∑ i∈S j,m j i)
    let G := ∑ j∈T,P j*(∑ i∈S j,w j i*bitEntropy (x j*v j i))
    let Δ := ∑ j∈T,P j*x j*(bitEntropy (z j)-(∑ i∈S j,w j i*bitEntropy (v j i)))
    let B := ∑ j∈T,P j*x j*(∑ i∈S j,w j i*tailKL b (v j i))
    let A := ∑ j∈T,P j*x j*((log 2)*(b*max (a-x j) 0/(1-b*x j)))
    (∑ j∈T,P j*bitEntropy (x j*z j))≤H →
    G+maskC a b*max (Δ-B-A) 0≤H := by
  classical
  let U := T.filter (fun j => P j≠0)
  have hsub : U⊆T := filter_subset _ _
  have he (f : J→ℝ) : (∑ j∈U,P j*f j) = ∑ j∈T,P j*f j := by
    unfold U
    rw [sum_filter]
    exact sum_congr rfl (fun j hj => by by_cases heq : P j=0 <;> simp [heq])
  dsimp only
  intro hH
  have hh := finite_entropy_smooth U S P x m q (H := H)
    (fun j hj => hP j (hsub hj)) ha ha' hb hb'
    (fun j hj => hx j (hsub hj)) (fun j hj => hm j (hsub hj))
    (fun j hj => hq j (hsub hj)) (fun j hj => hqm j (hsub hj))
    (fun j hj => hcell j (hsub hj) ((mem_filter.mp hj).2))
  dsimp only at hh
  have he' (f g : J→ℝ) : (∑ j∈U,P j*f j*g j) = ∑ j∈T,P j*f j*g j := by
    simpa only [mul_assoc] using he (fun j => f j*g j)
  simp only [he,he'] at hh
  exact hh hH

end
end FranklV10MaskedFiniteZero
#print axioms FranklV10MaskedFiniteZero.finite_entropy_smooth_zero
