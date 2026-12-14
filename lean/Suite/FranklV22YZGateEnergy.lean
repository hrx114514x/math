import Suite.FranklV22YZExteriorGram
open scoped BigOperators
namespace FranklV22YZGateEnergy
open Finset Real
variable {J : Type*}
theorem weighted_sq (S : Finset J) (w f : J→ℝ) (hw : ∀ i∈S,0≤w i) :
    (∑ i∈S,w i*f i)^2 ≤ (∑ i∈S,w i)*(∑ i∈S,w i*(f i)^2) := by
  let a := fun i => sqrt (w i)
  let b := fun i => sqrt (w i)*f i
  have H := sum_mul_sq_le_sq_mul_sq S a b
  have E1 : (∑ i∈S,a i*b i) = ∑ i∈S,w i*f i := by
    apply sum_congr rfl
    intro i hi
    unfold a b
    rw [←mul_assoc,←pow_two,sq_sqrt (hw i hi)]
  have E2 : (∑ i∈S,(a i)^2)=∑ i∈S,w i := by
    apply sum_congr rfl
    intro i hi
    exact sq_sqrt (hw i hi)
  have E3 : (∑ i∈S,(b i)^2)=∑ i∈S,w i*(f i)^2 := by
    apply sum_congr rfl
    intro i hi
    unfold b
    rw [mul_pow,sq_sqrt (hw i hi)]
  rwa [E1,E2,E3] at H
theorem threshold_gate_le_two_entropy [Fintype J] (w x f e : J→ℝ) (t : ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (hx : ∀ i,x i≤1)
    (he : ∀ i,(f i)^2≤2*e i) :
    let U := univ.filter (fun i => t≤x i)
    let L := univ.filter (fun i => x i<t)
    let A := ∑ i∈U,w i*x i
    (∑ i∈U,w i*f i)^2+(∑ i∈L,w i*f i)^2/(1-A) ≤
      2*(∑ i,w i*e i) := by
  dsimp only
  let U := univ.filter (fun i => t≤x i)
  let L := univ.filter (fun i => x i<t)
  let A := ∑ i∈U,w i*x i
  have hW : (∑ i∈U,w i)+(∑ i∈L,w i)=1 := by
    have h := sum_filter_add_sum_filter_not (s:=univ) (p := fun i => t≤x i) (f:=w)
    simpa [U,L,not_le,hn] using h
  have hE : (∑ i∈U,w i*e i)+(∑ i∈L,w i*e i)=∑ i,w i*e i := by
    have h := sum_filter_add_sum_filter_not (s:=univ) (p := fun i => t≤x i) (f:=fun i => w i*e i)
    simpa [U,L,not_le] using h
  have Al : A ≤ ∑ i∈U,w i := sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hx i)
  have Up : ∑ i∈U,w i ≤ 1 := by
    have h : 0≤∑ i∈L,w i := sum_nonneg fun i _ => hw i
    linarith
  have Lp : ∑ i∈L,w i ≤ 1-A := by linarith
  have Ue : (∑ i∈U,w i*(f i)^2)≤2*(∑ i∈U,w i*e i) := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (he i) (hw i))
  have Le : (∑ i∈L,w i*(f i)^2)≤2*(∑ i∈L,w i*e i) := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (he i) (hw i))
  have Us := weighted_sq U w f (fun i _ => hw i)
  have Ls := weighted_sq L w f (fun i _ => hw i)
  have Ugoal := Us.trans ((mul_le_of_le_one_left (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) Up).trans Ue)
  have Lgoal : (∑ i∈L,w i*f i)^2/(1-A) ≤ 2*(∑ i∈L,w i*e i) := by
    have H : 0≤1-A := (sum_nonneg (fun i _ => hw i)).trans Lp
    rcases eq_or_lt_of_le H with H|H
    · rw [← H,div_zero]
      exact (sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))).trans Le
    · apply (div_le_iff₀ H).2
      exact Ls.trans ((mul_le_mul_of_nonneg_right Lp (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))).trans
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left Le H.le))
  have final := add_le_add Ugoal Lgoal
  rw [←mul_add,hE] at final
  exact final
end FranklV22YZGateEnergy
#print axioms FranklV22YZGateEnergy.threshold_gate_le_two_entropy
