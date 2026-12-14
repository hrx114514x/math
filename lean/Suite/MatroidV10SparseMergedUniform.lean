import Suite.MatroidV10SparseMergedCap
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Last sentence of exact_sparse Lemma 3: every optimum on the actual
input multiset assigns exactly 1/d to each merged line. -/
theorem sparse_exact_plane_merged_uniform
    (edge : E → Finset V) (col : V → C) (d : ℕ)
    (hd : 2≤d) (hColors : Fintype.card C=d+1)
    (hSize : ∀ e,(edge e).card=d+1)
    (hColor : ∀ e c,∃! v,v∈edge e ∧ col v=c)
    (hInt : ∀ e f,∃ v,v∈edge e ∧ v∈edge f)
    (x : E → ℝ) (hx : x∈FKS.fracSet edge)
    (hX : (∑ e : E,x e)=(d:ℝ)) :
    ∀ e, rankLoad x (Finset.univ.filter (fun f => edge f=edge e)) = 1/(d:ℝ) := by
  classical
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hd0 : (0:ℝ)<d := by linarith
  have hNear : (d:ℝ)-1/(2*(d:ℝ)-1)<∑ e : E,x e := by
    rw [hX]
    have hh : (0:ℝ)<1/(2*(d:ℝ)-1) := one_div_pos.mpr (by linarith)
    linarith
  obtain ⟨z,hz,hZ,hCard,hUnif,hMeet,hAll,hP,hP'⟩ :=
    near_extremal_partite_family_is_exact_plane edge col d hd hColors hSize hColor hInt x hx hNear
  let F := {e : E // 0<z e}
  have hInj : Function.Injective (fun e : F => edge e.val) := by
    intro e f hef
    apply Subtype.ext
    by_contra h
    have hh := hMeet e.val f.val e.property f.property h
    change edge e.val=edge f.val at hef
    rw [hef,Finset.inter_self,hSize] at hh
    omega
  have hChoose (e : E) : ∃ t : F,edge t.val=edge e := by
    obtain ⟨f,hf,h⟩ := hAll e
    exact ⟨⟨f,hf⟩,h⟩
  choose project hProject using hChoose
  let load (e : F) := rankLoad x (Finset.univ.filter (fun f => edge f=edge e.val))
  have hFib (e : F) : Finset.univ.filter (fun f => edge f=edge e.val) =
      Finset.univ.filter (fun f => project f=e) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => hInj ((hProject f).trans h),fun h => (hProject f).symm.trans (congrArg (fun v : F => edge v.val) h)⟩
  have hSum : (∑ e : F,load e)=d := by
    simp only [load,hFib,rankLoad]
    exact (Finset.sum_fiberwise Finset.univ project x).trans hX
  have hCap (e : F) : load e≤1/(d:ℝ) := by
    have h := sparse_duplicate_line_cap edge x hx hInt e.val
    rw [hX,hSize] at h
    have h' : (d:ℝ)+(d:ℝ)*load e ≤ d+1 := by simpa [load] using h
    apply (le_div_iff₀ hd0).mpr
    nlinarith only [h']
  have hConst : (∑ _e : F,1/(d:ℝ))=d := by
    rw [Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul,Nat.cast_mul]
    field_simp [hd0.ne']
  have hZero : (∑ e : F,(1/(d:ℝ)-load e))=0 := by rw [Finset.sum_sub_distrib,hSum,hConst,sub_self]
  have hEq (e : F) : load e=1/(d:ℝ) := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset F))
      (f := fun a => 1/(d:ℝ)-load a) (fun a _ => sub_nonneg.mpr (hCap a)) (Finset.mem_univ e)
    rw [hZero] at hh
    linarith only [hh,hCap e]
  intro e
  simpa [load,hProject e] using hEq (project e)

#print axioms sparse_exact_plane_merged_uniform
end
end MatroidBounds
