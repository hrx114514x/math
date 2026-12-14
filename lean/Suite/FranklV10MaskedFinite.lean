import Suite.FranklV10MaskedAggregate
import Suite.FranklV10MaskedBase
import Suite.FranklV10MaskedTower

namespace FranklV10MaskedFinite
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedAggregate FranklV10MaskedBase FranklV10MaskedTower
noncomputable section
variable {I J : Type*}

/-- A finite posterior-cell ledger gives the full positive-part masked
correction, with genuine mass-normalized posterior forecasts in every
cell and no strict positivity requirement on its constituent atoms.
The starting entropy comparison is supplied by the caller. -/
theorem finite_entropy_smooth
    (T : Finset J) (S : J→Finset I) (P x : J→ℝ) (m q : J→I→ℝ) {a b H : ℝ}
    (hP : ∀ j∈T,0≤P j) (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hx : ∀ j∈T,x j∈Icc (0:ℝ) 1)
    (hm : ∀ j∈T,∀ i∈S j,0≤m j i) (hq : ∀ j∈T,∀ i∈S j,0≤q j i)
    (hqm : ∀ j∈T,∀ i∈S j,q j i≤m j i) (hcell : ∀ j∈T,0<∑ i∈S j,m j i) :
    let w := fun j i => m j i/(∑ k∈S j,m j k)
    let v := fun j i => q j i/m j i
    let z := fun j => (∑ i∈S j,q j i)/(∑ i∈S j,m j i)
    let G := ∑ j∈T,P j*(∑ i∈S j,w j i*bitEntropy (x j*v j i))
    let Δ := ∑ j∈T,P j*x j*(bitEntropy (z j)-(∑ i∈S j,w j i*bitEntropy (v j i)))
    let B := ∑ j∈T,P j*x j*(∑ i∈S j,w j i*tailKL b (v j i))
    let A := ∑ j∈T,P j*x j*((log 2)*(b*max (a-x j) 0/(1-b*x j)))
    (∑ j∈T,P j*bitEntropy (x j*z j))≤H →
    G+maskC a b*max (Δ-B-A) 0≤H := by
  dsimp only
  let w := fun j i => m j i/(∑ k∈S j,m j k)
  let v := fun j i => q j i/m j i
  let z := fun j => (∑ i∈S j,q j i)/(∑ i∈S j,m j i)
  let L := fun j => ∑ i∈S j,w j i*bitEntropy (x j*v j i)
  let F := fun j => bitEntropy (x j*z j)
  intro hH
  have hpost (j : J) (hj : j∈T) :
      (∀ i∈S j,0≤w j i) ∧ (∑ i∈S j,w j i)=1 ∧
      (∀ i∈S j,v j i∈Icc (0:ℝ) 1) ∧ (∑ i∈S j,w j i*v j i)=z j := by
    obtain ⟨hwn,hwt⟩ := posterior_normalized (S j) (m j) (hm j hj) (hcell j hj)
    exact ⟨hwn,hwt,fun i hi => posterior_unit (hm j hj i hi) (hq j hj i hi) (hqm j hj i hi),
      posterior_tower (S j) (m j) (q j) (hm j hj) (hq j hj) (hqm j hj)⟩
  change (∑ j∈T,P j*F j)≤H at hH
  have hL (j : J) (hj : j∈T) : L j≤F j := by
    obtain ⟨hwn,hwt,hv,hz⟩ := hpost j hj
    have hh := entropy_cell_baseline (S j) (w j) (v j) hwn hwt hv (hx j hj).1 (hx j hj).2
    simpa only [L,F,hz] using hh
  have h₀ : (∑ j∈T,P j*L j)≤H :=
    (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hL j hj) (hP j hj))).trans hH
  have hsum : (∑ j∈T,P j*L j)+(∑ j∈T,P j*(F j-L j))≤H := by
    rw [← sum_add_distrib]
    have he (j : J) : P j*L j+P j*(F j-L j)=P j*F j := by ring
    simpa only [he] using hH
  apply sum_mask_positive T P x (fun j => F j-L j)
    (fun j => bitEntropy (z j)-(∑ i∈S j,w j i*bitEntropy (v j i)))
    (fun j => ∑ i∈S j,w j i*tailKL b (v j i))
    (fun j => (log 2)*(b*max (a-x j) 0/(1-b*x j))) hP (maskC_nonneg ha ha' hb.le hb') h₀ hsum
  intro j hj
  obtain ⟨hwn,hwt,hv,hz⟩ := hpost j hj
  have hh := conditional_mask_smooth (S j) (w j) (v j) hwn hwt hv ha ha' hb hb' (hx j hj).1 (hx j hj).2
  simpa only [L,F,hz] using hh

end
end FranklV10MaskedFinite
#print axioms FranklV10MaskedFinite.finite_entropy_smooth
