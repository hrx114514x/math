import Suite.PrattResumeLogGridTail
import Suite.PrattResumeMiddleHarmonic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact summation of the three large-link rate terms on the grid.
    The power part is all scales, η and log parts only the middle ones. -/
theorem pratt_weighted_grid_budget
    (S : Finset ℕ) (f : ℕ→ℝ) (a u L x η C : ℝ) (σ : ℕ)
    (ha : (1/2:ℝ)≤a) (hu : 0<u) (hL : 0<L) (hU : 1≤Real.log L)
    (hxU : 2*Real.log L≤x) (hx : 4*a≤x)
    (hη : 0≤η) (hC : 0≤C) (hσ : 0<σ)
    (hS : ∀ i∈S,x≤((i+1:ℕ):ℝ)*a)
    (hRate : ∀ i∈S,
      let v := ((i+1:ℕ):ℝ)*a
      f i≤C*(4*(u^σ/(u+v)^(σ+1))+
        if v≤2*L then η/(Real.log L*v)+1/(v*(1+Real.log (v/Real.log L))^2) else 0)) :
    (∑ i∈S,f i) ≤ C*(4/((σ:ℝ)*a)+5*η/a+largeLinkLogPotential (Real.log L) (x/2)/a) := by
  classical
  let v (i : ℕ) := ((i+1:ℕ):ℝ)*a
  let p (i : ℕ) : ℝ := u^σ/(u+v i)^(σ+1)
  let H (i : ℕ) : ℝ := η/(Real.log L*v i)
  let B (i : ℕ) : ℝ := 1/(v i*(1+Real.log (v i/Real.log L))^2)
  let T := S.filter (fun i => v i≤2*L)
  have ha' : 0<a := by linarith
  have hU' : 0<Real.log L := by linarith
  have HP := pratt_power_tail_tsum u a hu ha' σ hσ
  have hP : (∑ i∈S,p i)≤1/((σ:ℝ)*a) :=
    (HP.1.sum_le_tsum S (fun i _=>(by unfold p v; positivity : 0≤p i))).trans HP.2
  let N := ⌊4*L⌋₊
  have hN : (N:ℝ)≤4*L := Nat.floor_le (by positivity)
  have hTi : T.image (fun i : ℕ=>i+1)⊆Finset.Icc 1 N := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hiV := (Finset.mem_filter.mp hi).2
    have H' := mul_le_mul_of_nonneg_left ha (show 0≤((i+1:ℕ):ℝ) by positivity)
    have HH : ((i+1:ℕ):ℝ)≤4*L := by unfold v at hiV; linarith
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (Nat.le_floor_iff (by positivity)).mpr HH⟩
  have hH : (∑ i∈T,H i)≤5*η/a := by
    have hI : Set.InjOn (fun i : ℕ=>i+1) (T : Set ℕ) := fun a _ b _ H=> Nat.succ.inj H
    calc
      _ = ∑ j∈T.image (fun i : ℕ=>i+1),η/(Real.log L*(((j:ℕ):ℝ)*a)) := by rw [Finset.sum_image hI]
      _ ≤ ∑ j∈Finset.Icc 1 N,η/(Real.log L*(((j:ℕ):ℝ)*a)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTi (fun _ _ _=>by positivity)
      _ ≤ _ := pratt_middle_harmonic_threshold η L a N hη hL ha' hU hN
  have hB : (∑ i∈T,B i)≤largeLinkLogPotential (Real.log L) (x/2)/a :=
    pratt_log_grid_tail T a x (Real.log L) ha' hU' hxU hx
      (fun i hi=>hS i (Finset.mem_filter.mp hi).1)
  calc
    _ ≤ ∑ i∈S,C*(4*p i+(if v i≤2*L then H i+B i else 0)) := Finset.sum_le_sum hRate
    _ = C*(4*(∑ i∈S,p i)+(∑ i∈T,H i)+(∑ i∈T,B i)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
      change C*(4*(∑ i∈S,p i)+(∑ i∈T,(H i+B i)))=_
      rw [Finset.sum_add_distrib]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ 4*(1/((σ:ℝ)*a))+5*η/a+largeLinkLogPotential (Real.log L) (x/2)/a :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) hH) hB
        _ = _ := by ring

#print axioms pratt_weighted_grid_budget
end
end Pratt
