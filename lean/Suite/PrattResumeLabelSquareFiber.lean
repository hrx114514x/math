import Suite.PrattResumeLabelSquareWeights
namespace Pratt
open scoped BigOperators Classical
noncomputable section

theorem pratt_label_square_weight_card (P : Finset ℕ) (hP : ∀ q∈P,q.Prime) (d : ℕ) :
    ((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2=d)).card≤2 := by
  let S := (P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2=d)
  change S.card≤2
  by_cases HS : S.Nonempty
  · obtain ⟨z,hz⟩:=HS
    obtain ⟨hm,hd⟩:=Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hm
    have hp := hP _ ha
    have hq := hP _ hb
    have hSplit (w : ℕ×ℕ) (hw : w∈S) :
        w.1.Prime ∧ w.2.Prime ∧ prattLabelPairDivisor w.1 w.2=d := by
      have H := Finset.mem_filter.mp hw
      exact ⟨hP _ (Finset.mem_product.mp H.1).1,hP _ (Finset.mem_product.mp H.1).2,H.2⟩
    have hFst (w : ℕ×ℕ) (hw : w∈S) : w.1∣d := by
      have H := (hSplit w hw).2.2
      rw [←H]
      by_cases h : w.1=w.2
      · simp [prattLabelPairDivisor,h]
      · simp [prattLabelPairDivisor,h]
    have hUnique (w w' : ℕ×ℕ) (hw : w∈S) (hw' : w'∈S) (he : w.1=w'.1) : w.2=w'.2 := by
      obtain ⟨a,b⟩:=w
      obtain ⟨a',b'⟩:=w'
      dsimp at he
      subst a'
      obtain ⟨hpa,hpb,H⟩:=hSplit (a,b) hw
      obtain ⟨_,hpb',H'⟩:=hSplit (a,b') hw'
      dsimp at hpa hpb hpb' H H'
      by_cases E : a=b <;> by_cases E' : a=b'
      · exact E.symm.trans E'
      · rw [prattLabelPairDivisor,if_pos E] at H
        rw [prattLabelPairDivisor,if_neg E',←H] at H'
        have hh := Nat.mul_lt_mul_of_pos_left hpb'.one_lt hpa.pos
        omega
      · rw [prattLabelPairDivisor,if_pos E'] at H'
        rw [prattLabelPairDivisor,if_neg E,←H'] at H
        have hh := Nat.mul_lt_mul_of_pos_left hpb.one_lt hpa.pos
        omega
      · rw [prattLabelPairDivisor,if_neg E] at H
        rw [prattLabelPairDivisor,if_neg E'] at H'
        exact Nat.eq_of_mul_eq_mul_left hpa.pos (H.trans H'.symm)
    have hInj : Set.InjOn Prod.fst (↑S : Set (ℕ×ℕ)) :=
      fun a ha b hb e=>Prod.ext e (hUnique a b ha hb e)
    have hSub : S.image Prod.fst ⊆ {z.1,z.2} := by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      have H := (hSplit w hw).1
      have HD := hFst w hw
      by_cases E : z.1=z.2
      · rw [prattLabelPairDivisor,if_pos E] at hd
        have hq' := (Nat.dvd_prime hp).mp (hd ▸ HD)
        simp [E] at *
        exact hq'.resolve_left H.ne_one
      · rw [prattLabelPairDivisor,if_neg E] at hd
        have H' := (H.dvd_mul.mp (hd ▸ HD))
        exact Finset.mem_insert.mpr (H'.imp
          (fun h=>(Nat.dvd_prime hp).mp h |>.resolve_left H.ne_one)
          (fun h=>Finset.mem_singleton.mpr ((Nat.dvd_prime hq).mp h |>.resolve_left H.ne_one)))
    exact (Finset.card_image_of_injOn hInj).symm.le.trans
      ((Finset.card_le_card hSub).trans (by simpa using (Finset.card_insert_le z.1 ({z.2} : Finset ℕ))))
  · simp [Finset.not_nonempty_iff_eq_empty.mp HS]

theorem pratt_label_square_weight_uniform (P : Finset ℕ) (hP : ∀ q∈P,q.Prime)
    (Y : ℕ→ℝ) (M : ℝ) (hM : 0≤M) (hY : ∀ q∈P, |Y q|≤M) :
    ∀ d, |prattLabelSquareWeight P Y d|≤2*M^2 := by
  intro d
  let S := (P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2=d)
  change |∑ z∈S,Y z.1*Y z.2|≤_
  calc
    _ ≤ ∑ z∈S,|Y z.1*Y z.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z∈S,M^2 := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨h1,h2⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      rw [abs_mul,pow_two]
      exact mul_le_mul (hY _ h1) (hY _ h2) (abs_nonneg _) hM
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast pratt_label_square_weight_card P hP d) (sq_nonneg _)

#print axioms pratt_label_square_weight_card
#print axioms pratt_label_square_weight_uniform
end
end Pratt
