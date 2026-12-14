import Suite.MatroidV22SparseNoPlaneLocal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {L V : Type} [DecidableEq L] [DecidableEq V]

/-- Truncated-plane line-mass error in Exact Sparse §11, counting all
lines, including those of zero load. -/
theorem sparse_plane_merged_mass_error
    (Lines : Finset L) (Pts : Finset V) (edge : L→Finset V) (w : L→ℝ)
    (d : ℕ) (hd : 0<d) (hP : Pts.card=(d+1)*d)
    (hSize : ∀ l∈Lines,(edge l).card=d+1)
    (hInc : ∀ l∈Lines,∀ m∈Lines,l≠m → (edge l∩edge m).card=1)
    (hSub : ∀ l∈Lines,edge l⊆Pts)
    (hDeg : ∀ v∈Pts,(Lines.filter (fun l => v∈edge l)).card=d)
    (hCap : ∀ v∈Pts,(∑ l∈Lines.filter (fun l => v∈edge l),w l)≤1)
    (Δ : ℝ) (hΔ : 0≤Δ) (hMass : (∑ l∈Lines,w l)=(d:ℝ)-Δ) :
    (∑ l∈Lines,|w l-1/(d:ℝ)|)≤((d:ℝ)+1+d)*Δ := by
  classical
  let p (v : V) := ∑ l∈Lines.filter (fun l => v∈edge l),w l
  let s (v : V) := 1-p v
  have hNon (v : V) (hv : v∈Pts) : 0≤s v := sub_nonneg.mpr (hCap v hv)
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  have hSumP : (∑ v∈Pts,p v)=((d:ℝ)+1)*((d:ℝ)-Δ) := by
    unfold p
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm,← hMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← Finset.sum_filter]
    have he : Pts.filter (fun v => v∈edge l)=edge l := by ext v; simp [and_iff_right_of_imp fun hv => hSub l hl hv]
    rw [he,Finset.sum_const,nsmul_eq_mul,hSize l hl,Nat.cast_add,Nat.cast_one]
  have hSumS : (∑ v∈Pts,s v)=((d:ℝ)+1)*Δ := by
    unfold s
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hP,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hSumP]
    ring
  have hLine (l : L) (hl : l∈Lines) :
      (∑ v∈edge l,s v)=1+Δ-(d:ℝ)*w l := by
    have hPsum : (∑ v∈edge l,p v)=(∑ m∈Lines,((edge l∩edge m).card:ℝ)*w m) := by
      unfold p
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul]
    have hWsum : (∑ m∈Lines,((edge l∩edge m).card:ℝ)*w m)=((d:ℝ)+1)*w l+((d:ℝ)-Δ-w l) := by
      rw [← Finset.sum_erase_add _ _ hl,Finset.inter_self,hSize l hl,Nat.cast_add,Nat.cast_one]
      have hEq : (∑ m∈Lines.erase l,((edge l∩edge m).card:ℝ)*w m)=∑ m∈Lines.erase l,w m := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hInc l hl m (Finset.mem_of_mem_erase hm) (fun h => (Finset.mem_erase.mp hm).1 h.symm),Nat.cast_one,one_mul]
      rw [hEq]
      have hE := Finset.sum_erase_add Lines w hl
      linarith only [hMass,hE]
    unfold s
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hSize l hl,Nat.cast_add,Nat.cast_one,hPsum,hWsum]
    ring
  have hSumLine : (∑ l∈Lines,∑ v∈edge l,s v)=(d:ℝ)*∑ v∈Pts,s v := by
    have hExt (l : L) (hl : l∈Lines) : (∑ v∈edge l,s v)=∑ v∈Pts, if v∈edge l then s v else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [and_iff_right_of_imp (fun hv => hSub l hl hv)]
    rw [Finset.sum_congr rfl hExt,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hDeg v hv]
  have hLineCnt : Lines.card=d*d := by
    have hIt : (∑ l∈Lines,(edge l).card)=∑ v∈Pts,(Lines.filter (fun l => v∈edge l)).card := by
      have hExt (l : L) (hl : l∈Lines) : (edge l).card=∑ v∈Pts,if v∈edge l then 1 else 0 := by
        rw [← Finset.sum_filter]
        have he : Pts.filter (fun v => v∈edge l)=edge l := by ext v; simp [and_iff_right_of_imp fun hv => hSub l hl hv]
        simp [he]
      rw [Finset.sum_congr rfl hExt,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_filter]
      simp
    rw [Finset.sum_congr rfl hSize,Finset.sum_congr rfl hDeg,Finset.sum_const,Finset.sum_const,hP] at hIt
    have hh : Lines.card*(d+1)=d*d*(d+1) := by simpa [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hIt
    exact Nat.eq_of_mul_eq_mul_right (by omega) hh
  calc
    _ ≤ ∑ l∈Lines,((∑ v∈edge l,s v)+Δ)/(d:ℝ) := by
      apply Finset.sum_le_sum
      intro l hl
      have hu : (d:ℝ)*(w l-1/(d:ℝ))=Δ-(∑ v∈edge l,s v) := by
        rw [hLine l hl]
        field_simp [hD.ne']
        ring
      apply (le_div_iff₀ hD).mpr
      have hNonS : 0≤∑ v∈edge l,s v := Finset.sum_nonneg (fun v hv => hNon v (hSub l hl hv))
      calc
        _ = |(d:ℝ)*(w l-1/(d:ℝ))| := by rw [abs_mul,abs_of_pos hD,mul_comm]
        _ = |Δ-(∑ v∈edge l,s v)| := by rw [hu]
        _ ≤ _ := by
          linarith only [abs_le.mpr (show -(Δ+∑ v∈edge l,s v)≤Δ-(∑ v∈edge l,s v) ∧
            Δ-(∑ v∈edge l,s v)≤Δ+∑ v∈edge l,s v from ⟨by linarith,by linarith⟩)]
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,hSumLine,hSumS,Finset.sum_const,nsmul_eq_mul,hLineCnt,Nat.cast_mul]
      field_simp [hD.ne']
      ring

#print axioms sparse_plane_merged_mass_error
end
end MatroidBounds
