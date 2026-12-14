import Suite.PrattResumeLabelWeightedCofactor

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact change of variables h=d*v in the marked label calculation.
    Every divisor occurs once and only once; h=0 is never allowed. -/
theorem pratt_marked_divisor_reindex (N : ℕ) (W ρ F : ℕ→ℝ) :
    (∑ z∈((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun z : ℕ×ℕ=>z.1*z.2≤N),
      W z.1*ρ z.2*F (z.1*z.2)) =
    ∑ h∈Finset.Icc 1 N,prattMarkedCoefficient W ρ h*F h := by
  classical
  let S := ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun z : ℕ×ℕ=>z.1*z.2≤N)
  let H := Finset.Icc 1 N
  let f (z : ℕ×ℕ) := z.1*z.2
  have hMaps : ∀ z∈S,f z∈H := by
    intro z hz
    obtain ⟨hZ,hf⟩:=Finset.mem_filter.mp hz
    obtain ⟨hD,hV⟩:=Finset.mem_product.mp hZ
    have HP : 0<f z := Nat.mul_pos (Finset.mem_Icc.mp hD).1 (Finset.mem_Icc.mp hV).1
    exact Finset.mem_Icc.mpr ⟨HP,hf⟩
  change (∑ z∈S,_) = ∑ h∈H,_
  rw [←Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' := Finset.mem_Icc.mp hh
  have hp : 0<h := hh'.1
  let g (d : ℕ) := (d,h/d)
  have E : (S.filter fun z=>f z=h)=h.divisors.image g := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hf⟩:=Finset.mem_filter.mp hz
      obtain ⟨hz,hfN⟩:=Finset.mem_filter.mp hz
      obtain ⟨hD,hV⟩:=Finset.mem_product.mp hz
      have hd : 0<z.1 := (Finset.mem_Icc.mp hD).1
      have hDiv : z.1∣h := ⟨z.2,hf.symm⟩
      have Eq : h/z.1=z.2 := by
        change z.1*z.2=h at hf
        rw [←hf,Nat.mul_comm,Nat.mul_div_cancel _ hd]
      exact Finset.mem_image.mpr ⟨z.1,Nat.mem_divisors.mpr ⟨hDiv,hp.ne'⟩,
        Prod.ext rfl Eq⟩
    · intro hz
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hdD,_⟩:=Nat.mem_divisors.mp hd
      have hdp : 0<d := Nat.pos_of_dvd_of_pos hdD hp
      have hdl := Nat.le_of_dvd hp hdD
      have HVp := Nat.div_pos hdl hdp
      have HV := Nat.div_le_self h d
      have Em : f (g d)=h := by
        dsimp [f,g]
        rw [Nat.mul_comm,Nat.div_mul_cancel hdD]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hdp,hdl.trans hh'.2⟩,Finset.mem_Icc.mpr ⟨HVp,HV.trans hh'.2⟩⟩,
        by change f (g d)≤N; rw [Em]; exact hh'.2⟩,Em⟩
  rw [E,Finset.sum_image (fun a _ b _ E=>congrArg Prod.fst E),prattMarkedCoefficient,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  dsimp [g]
  rw [Nat.mul_comm d (h/d),Nat.div_mul_cancel hd']

#print axioms pratt_marked_divisor_reindex
end
end Pratt
