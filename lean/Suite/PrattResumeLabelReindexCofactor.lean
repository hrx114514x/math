import Suite.PrattResumeLabelMarkedReindex

namespace Pratt
open scoped BigOperators Classical
noncomputable section

/-- Exact positive change of variables m=a*v at finite cutoff. -/
theorem pratt_label_reindex_cofactor_division (N a : ℕ) (ha : 0<a) (F : ℕ→ℝ) :
    (∑ m∈(Finset.Icc 1 N).filter (fun m=>a∣m),F (m/a)) =
      ∑ v∈(Finset.Icc 1 N).filter (fun v=>a*v≤N),F v := by
  let S := (Finset.Icc 1 N).filter (fun m=>a∣m)
  have HI : Set.InjOn (fun m : ℕ=>m/a) (S:Set ℕ) := by
    intro m hm n hn H
    have hmD := (Finset.mem_filter.mp hm).2
    have hnD := (Finset.mem_filter.mp hn).2
    exact (Nat.div_mul_cancel hmD).symm.trans ((congrArg (·*a) H).trans (Nat.div_mul_cancel hnD))
  have E : S.image (fun m=>m/a)=(Finset.Icc 1 N).filter (fun v=>a*v≤N) := by
    ext v
    constructor
    · intro hv
      obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨H₁,H₂⟩:=Finset.mem_filter.mp hm
      obtain ⟨hm₁,hm₂⟩:=Finset.mem_Icc.mp H₁
      have hV : 0<m/a := Nat.div_pos (Nat.le_of_dvd hm₁ H₂) ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hV,(Nat.div_le_self m a).trans hm₂⟩,
        (Nat.mul_div_cancel' H₂).le.trans hm₂⟩
    · intro hv
      obtain ⟨H₁,H₂⟩:=Finset.mem_filter.mp hv
      have hv₁ : 0<v := (Finset.mem_Icc.mp H₁).1
      refine Finset.mem_image.mpr ⟨a*v,Finset.mem_filter.mpr ⟨
        Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hv₁,H₂⟩,dvd_mul_right a v⟩,?_⟩
      rw [Nat.mul_comm,Nat.mul_div_cancel _ ha]
  exact (Finset.sum_image (fun m hm n hn h=>HI hm hn h)).symm.trans (by rw [E])

#print axioms pratt_label_reindex_cofactor_division
end
end Pratt
