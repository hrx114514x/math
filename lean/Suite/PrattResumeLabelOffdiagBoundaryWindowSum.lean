import Suite.PrattResumeLabelOffdiagBoundaryWindow
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_label_offdiag_boundary_window_sum (X : ℕ) (F : ℕ×ℕ→ℝ) :
    (∑ z∈prattLabelOffdiagBoundaryTriples X,F z.2)=
      ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        ∑ z∈((children p×ˢchildren p).filter
          (fun z=>z.1<z.2 ∧ z.1*z.2∉prattLabelSourceCutoff X)),F z := by
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let V := prattLabelOffdiagBoundaryTriples X
  let E (p : ℕ) := (children p×ˢchildren p).filter
    (fun z=>z.1<z.2 ∧ z.1*z.2∉prattLabelSourceCutoff X)
  change (∑ z∈V,F z.2)=∑ p∈P,∑ z∈E p,F z
  have hWin : Finset.Ioc X (2*X) = Finset.Icc (X+1) (2*X) := by
    ext p
    simp only [Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hMap : ∀ z∈V,z.1∈P := by
    intro z hz
    have H:=(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    rwa [hWin] at H
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro p hp
  let R := V.filter (fun z=>z.1=p)
  change (∑ z∈R,F z.2)=∑ z∈E p,F z
  symm
  apply Finset.sum_bij (fun z _=>(p,z))
  · intro z hz
    obtain ⟨hS,hlt,hcut⟩:=Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩:=Finset.mem_product.mp hS
    have hP := (Finset.mem_filter.mp hp).2
    have hN : 0<p-1 := by have h:=hP.two_le; omega
    have hI (n : ℕ) (hn : n∈children p) : n∈Finset.Icc 1 (2*X) := by
      have h₀ := (child_prime hn).pos
      have hU := Nat.le_of_dvd hN (Nat.dvd_of_mem_primeFactors hn)
      exact Finset.mem_Icc.mpr ⟨h₀,by have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,h₁,h₂,hlt,hcut⟩,rfl⟩
    · rwa [hWin]
    · exact Finset.mem_product.mpr ⟨hI z.1 h₁,hI z.2 h₂⟩
  · intro a _ b _ h
    exact congrArg Prod.snd h
  · intro z hz
    obtain ⟨hV,he⟩:=Finset.mem_filter.mp hz
    obtain ⟨_,hq,hr,hlt,hcut⟩:=Finset.mem_filter.mp hV
    refine ⟨z.2,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hlt,hcut⟩,
      Prod.ext he.symm rfl⟩ <;> rwa [←he]
  · intros
    rfl

#print axioms pratt_label_offdiag_boundary_window_sum
end
end Pratt
