import Suite.MatroidV10SparseReciprocalIncidence

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C V : Type} [Fintype C] [DecidableEq E] [DecidableEq C] [DecidableEq V]

/-- The universal star manuscript on actual tagged partite lines.
Members of the complementary family need not intersect one another. -/
theorem universal_star_original_inequality
    (s : C→E→V) (col : V→C) (hCol : ∀ c e,col (s c e)=c)
    (d : ℕ) (hd : 0<d) (hC : Fintype.card C=d+1)
    (A B : Finset E) (i₀ : C) (p : V)
    (hA : ∀ a∈A,s i₀ a=p) (hB : ∀ b∈B,s i₀ b≠p)
    (x : E→ℝ) (hx : ∀ e,0≤x e) (hPos : 0<rankLoad x A)
    (hMeet : ∀ a∈A,∀ b∈B,∃ c,s c a=s c b)
    (hCap : ∀ v,rankLoad x (A.filter (fun e => v∈(Finset.univ : Finset C).image (fun c => s c e)))+
      rankLoad x (B.filter (fun e => v∈(Finset.univ : Finset C).image (fun c => s c e)))≤1) :
    rankLoad x A+rankLoad x B≤d := by
  classical
  let U := A.filter (fun e => 0<x e)
  let ed (e : E) := ((Finset.univ : Finset C).erase i₀).image (fun c => s c e)
  have hu (e : E) (he : e∈U) : e∈A := (Finset.mem_filter.mp he).1
  have hM : rankLoad x U=rankLoad x A := Finset.sum_subset (Finset.filter_subset _ _)
    (fun e he h => le_antisymm (le_of_not_gt (fun hp => h (Finset.mem_filter.mpr ⟨he,hp⟩))) (hx e))
  have hCard (e : E) : (ed e).card=d := by
    unfold ed
    rw [Finset.card_image_of_injective _ (fun c f h => by simpa only [hCol] using congrArg col h),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hC]
    omega
  by_cases hb : 0<rankLoad x B
  · have hV (v : V) : rankLoad x (U.filter (fun e => v∈ed e))+
        rankLoad x (B.filter (fun e => v∈ed e))≤1 := by
      have hSub (e : E) : v∈ed e → v∈(Finset.univ : Finset C).image (fun c => s c e) :=
        fun h => Finset.image_subset_image (Finset.erase_subset _ _) h
      apply le_trans _ (hCap v)
      exact add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr
          ⟨hu e (Finset.mem_filter.mp he).1,hSub e (Finset.mem_filter.mp he).2⟩) (fun e _ _ => hx e))
        (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp he).1,hSub e (Finset.mem_filter.mp he).2⟩) (fun e _ _ => hx e))
    have hQ := sparse_reciprocal_real_incidence U B ed x d hd (fun e he => (Finset.mem_filter.mp he).2)
      (fun e _ => hx e) (fun e _ => hCard e) (fun e _ => (hCard e).le) hV (hM.symm ▸ hPos) hb
    have hZero (a : E) (ha : a∈U) : B.filter (fun b => Disjoint (ed a) (ed b))=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro b he
      obtain ⟨hb,hD⟩ := Finset.mem_filter.mp he
      obtain ⟨c,h⟩ := hMeet a (hu a ha) b hb
      have hc : c≠i₀ := by
        rintro rfl
        exact hB b hb (h.symm.trans (hA a (hu a ha)))
      have hC' : c∈(Finset.univ : Finset C).erase i₀ := Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩
      exact Finset.disjoint_left.mp hD (Finset.mem_image_of_mem _ hC')
        (h ▸ Finset.mem_image_of_mem _ hC')
    dsimp only at hQ
    have hmiss : (∑ a∈U,x a*rankLoad x (B.filter (fun b => Disjoint (ed a) (ed b))))=0 := by
      exact Finset.sum_eq_zero (fun a ha => by rw [hZero a ha]; simp [rankLoad])
    rw [hmiss,zero_div,mul_zero,add_zero] at hQ
    exact hM ▸ hQ
  · have hBz : rankLoad x B=0 := le_antisymm (le_of_not_gt hb) (Finset.sum_nonneg (fun e _ => hx e))
    have hPA : A.filter (fun e => p∈(Finset.univ : Finset C).image (fun c => s c e))=A :=
      Finset.filter_true_of_mem (fun e he => Finset.mem_image.mpr ⟨i₀,Finset.mem_univ _,hA e he⟩)
    have hh := hCap p
    rw [hPA] at hh
    have hn : 0≤rankLoad x (B.filter (fun e => p∈(Finset.univ : Finset C).image (fun c => s c e))) :=
      Finset.sum_nonneg (fun e _ => hx e)
    have hd' : (1:ℝ)≤d := by exact_mod_cast hd
    linarith only [hh,hn,hd',hBz]

#print axioms universal_star_original_inequality
end
end MatroidBounds
