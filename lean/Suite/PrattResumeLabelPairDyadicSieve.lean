import Suite.PrattResumeLabelPairEuler
import Suite.PrattResumeLabelGeometricVariableSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelPrimePairDyad (b R : ℕ) : Finset ℕ :=
  (Finset.Icc (R+1) (2*R)).filter (fun r=>r.Prime ∧ (b*r+1).Prime)

theorem pratt_label_pair_dyadic_sieve (b R : ℕ) (z : ℝ) (hb : 0<b)
    (hz : 2≤z) (hzR : z≤(R:ℝ)) :
    ((prattLabelPrimePairDyad b R).card:ℝ)≤
      (R:ℝ)*prattLabelGeometricSieveConstant*(8/Real.log z)^2*((b:ℝ)/(b.totient:ℝ))+
        ((⌈z^4⌉₊:ℕ):ℝ)^2 := by
  let T (r : ℕ) := r.Prime ∧ (b*r+1).Prime
  let Q := R+1
  have hS := pratt_label_geometric_variable_sieve z Q R hz (prattLabelPairResidues b)
    (fun x=>T (Q+x)) (pratt_label_pair_residue_dim b) (by
      intro x hx ht p hp hbad
      have hpP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hpc : p≤⌊z⌋₊ := by
        have H := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        omega
      have hpz : (p:ℝ)≤z :=
        (Nat.cast_le.mpr hpc).trans (Nat.floor_le (by linarith))
      have hpn : p≤R := by exact_mod_cast hpz.trans hzR
      have hLT : p<Q+x := by dsimp [Q]; omega
      have hMul : Q+x≤b*(Q+x) := by
        exact (one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hb)
      rcases (pratt_label_absent_and_affine_mem b (Q+x) p hpP True True).mp hbad with hpD | hpD
      · exact hLT.ne ((Nat.dvd_prime_two_le ht.1 hpP.two_le).mp hpD.2)
      · exact (hLT.trans_le (hMul.trans (Nat.le_succ _))).ne
          ((Nat.dvd_prime_two_le ht.2 hpP.two_le).mp hpD.2))
  have hReindex :
      (∑ x∈Finset.range R,if T (Q+x) then (1:ℤ) else 0)=
        ∑ r∈Finset.Icc (R+1) (2*R),if T r then (1:ℤ) else 0 := by
    refine Finset.sum_bij (fun x _=>Q+x) ?_ ?_ ?_ ?_
    · intro x hx
      have h := Finset.mem_range.mp hx
      exact Finset.mem_Icc.mpr (by dsimp [Q]; omega)
    · intro x _ y _ h
      change Q+x=Q+y at h
      omega
    · intro r hr
      have h := Finset.mem_Icc.mp hr
      exact ⟨r-Q,Finset.mem_range.mpr (by dsimp [Q]; omega),by dsimp [Q]; omega⟩
    · intros
      rfl
  rw [hReindex,←Finset.sum_filter] at hS
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Int.cast_natCast] at hS
  change ((prattLabelPrimePairDyad b R).card:ℝ)≤_ at hS
  have hE := pratt_label_pair_euler_density z b hz hb
  refine hS.trans (add_le_add_right ((mul_le_mul_of_nonneg_left hE ?_).trans_eq (by ring)) _)
  exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

#print axioms pratt_label_pair_dyadic_sieve
end
end Pratt
