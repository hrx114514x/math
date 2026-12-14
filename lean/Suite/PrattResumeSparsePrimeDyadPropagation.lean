import Suite.PrattResumeSparseDyadExclusionLimit

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section

def prattSparsePrimeDyad (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter Nat.Prime

def prattSparsePrimeDyadShiftHits (X : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (prattSparsePrimeDyad X).filter (fun n=>∃ p∈P,p∣n-1)

theorem pratt_prime_dyad_shift_hits_from_reciprocal (X : ℕ) (X0 : 0<X)
    (P : Finset ℕ) (hP : ∀ p∈P,0<p) :
    ((prattSparsePrimeDyadShiftHits X P).card:ℝ)≤(2*(X:ℝ))*(∑ p∈P,1/(p:ℝ)) := by
  let D := prattSparsePrimeDyad X
  let T := Finset.Icc 1 (2*X)
  let f (n p : ℕ) : ℝ := if p∣n-1 then 1 else 0
  have f0 (n p : ℕ) : 0≤f n p := by dsimp [f]; split_ifs <;> norm_num
  have form : ((prattSparsePrimeDyadShiftHits X P).card:ℝ)=
      ∑ n∈D, if ∃ p∈P,p∣n-1 then 1 else 0 := by
    simp only [prattSparsePrimeDyadShiftHits,D,Finset.sum_boole]
  rw [form]
  calc
    _≤∑ n∈D,∑ p∈P,f n p := by
      apply Finset.sum_le_sum
      intro n _
      split
      · rename_i e
        obtain ⟨p,hp,hd⟩ := e
        have H := Finset.single_le_sum (f:=fun p=>f n p) (fun p _=>f0 n p) hp
        simpa only [f,if_pos hd] using H
      · exact Finset.sum_nonneg (fun p _=>f0 n p)
    _ = ∑ p∈P,∑ n∈D,f n p := Finset.sum_comm
    _ ≤ ∑ p∈P,2*(X:ℝ)*(1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      let S := D.filter (fun n=>p∣n-1)
      have eS : (∑ n∈D,f n p)=(S.card:ℝ) := by simp [f,S,Finset.sum_boole]
      have inj : Set.InjOn (fun n : ℕ=>n-1) (S:Set ℕ) := by
        intro u hu v hv h
        have huD := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hvD := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        change u-1=v-1 at h
        omega
      have hSub : S.image (fun n : ℕ=>n-1)⊆ T.filter (fun m=>p∣m) := by
        intro m hm
        obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hm
        have hD := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,(Finset.mem_filter.mp hn).2⟩
      have W := Finset.card_le_card hSub
      rw [Finset.card_image_of_injOn inj,pratt_card_positive_multiples_eq _ _ (hP p hp)] at W
      have E : (S.card:ℝ)≤((2*X/p:ℕ):ℝ) := by exact_mod_cast W
      have R : (((2*X/p:ℕ):ℝ))*(p:ℝ)≤2*(X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) p
      rw [eS]
      exact E.trans (by simpa only [div_eq_mul_inv,one_mul] using
        (le_div_iff₀ (by exact_mod_cast hP p hp)).mpr R)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Literal prime outcomes, allowing the single logarithmic loss in
the manuscript. The only extra input is the ordinary lower bound on
the size of that very prime dyad. -/
theorem pratt_sparse_propagated_square_prime_dyad (δ C c : ℝ)
    (hδ : 0<δ) (hC : 0≤C) (hc : 0<c) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y H : ℕ, 0<X → 2≤Y →
      prattSparseDoubleLog X=T →
      Real.exp (T^(1+δ))≤Y → (H:ℝ)≤C*T →
      c*(X:ℝ)/Real.log (((2*X:ℕ):ℝ))≤((prattSparsePrimeDyad X).card:ℝ) →
      ((prattSparsePrimeDyadShiftHits X (prattSparsePropagatedPowerLabels (2*X) Y 2 H)).card:ℝ)/
        ((prattSparsePrimeDyad X).card:ℝ)≤8*(C+1)/c*Real.exp (-(T^(1+δ)/4)) := by
  have pow4 := (tendsto_rpow_atTop hδ).eventually_ge_atTop 4
  filter_upwards [pratt_sparse_square_actual_propagation_asymptotic δ C hδ hC,
    pow4,eventually_ge_atTop (1:ℝ)] with T HT H4 hT
  intro X Y H X0 Y2 E YY Ht Hcount
  let P := prattSparsePropagatedPowerLabels (2*X) Y 2 H
  let N := ((prattSparsePrimeDyad X).card:ℝ)
  have ex : (2:ℕ)≤2*X := by omega
  have HM := HT (2*X) Y H ex Y2 E YY Ht
  have Q := pratt_prime_dyad_shift_hits_from_reciprocal X X0 P
    (fun _ h=>(pratt_sparse_propagated_label_prime h).pos)
  have hLog : 0<Real.log (((2*X:ℕ):ℝ)) := Real.log_pos (by exact_mod_cast ex)
  have LX : Real.log (((2*X:ℕ):ℝ))=Real.exp T := by
    rw [←E,prattSparseDoubleLog,Real.exp_log hLog]
  rw [LX] at Hcount
  have x0 : 0<(X:ℝ) := by exact_mod_cast X0
  have n0 : 0<N := (div_pos (mul_pos hc x0) (Real.exp_pos _)).trans_le Hcount
  have hT0 : 0<T := by linarith
  have tsmall : T≤T^(1+δ)/4 := by
    rw [Real.rpow_add hT0,Real.rpow_one]
    have H := mul_le_mul_of_nonneg_left H4 hT0.le
    linarith
  have gRel : 0≤8*(C+1)/c*Real.exp (-(T^(1+δ)/4)) := by positivity
  have nrel := mul_le_mul_of_nonneg_left Hcount gRel
  have upper := Q.trans (mul_le_mul_of_nonneg_left HM (by positivity : 0≤2*(X:ℝ)))
  apply (div_le_iff₀ n0).mpr
  refine upper.trans (?_ : (2*(X:ℝ))*(4*(C+1)*Real.exp (-(T^(1+δ)/2))) ≤ _)
  refine le_trans ?_ nrel
  have E' : (8*(C+1)/c*Real.exp (-(T^(1+δ)/4)))*(c*(X:ℝ)/Real.exp T)=
      (8*(C+1)*(X:ℝ))*Real.exp (-(T^(1+δ)/4)-T) := by
    calc
      _= (8*(C+1)*(X:ℝ))*(Real.exp (-(T^(1+δ)/4))*(Real.exp T)⁻¹) := by
        field_simp [hc.ne',Real.exp_ne_zero T] <;> ac_rfl
      _=_ := by rw [←Real.exp_neg T,←Real.exp_add]; rfl
  rw [E']
  rw [show 2*(X:ℝ)*(4*(C+1)*Real.exp (-(T^(1+δ)/2)))=
    (8*(C+1)*(X:ℝ))*Real.exp (-(T^(1+δ)/2)) by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

#print axioms pratt_prime_dyad_shift_hits_from_reciprocal
#print axioms pratt_sparse_propagated_square_prime_dyad
end
end Pratt
