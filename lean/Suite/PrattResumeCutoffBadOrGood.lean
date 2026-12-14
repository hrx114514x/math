import Suite.PrattResumeLiteralLastBadCut
import Suite.PrattResumeCutoffWordExact
import Suite.PrattResumeFinitePrimeWords

namespace Pratt
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_cutoff_word_two (Y q : ℕ) (w : List ℕ) (hY : 3≤Y)
    (hw : cutoffPrimeWord Y q w) : ∀ m∈w,2≤m := by
  induction w generalizing q with
  | nil => simp
  | cons m w ih =>
    have H := hw.2 0 (by omega)
    have H' := hw.2 1 (by simp)
    change Y≤q ∧ q.Prime at H
    change Y≤m*q+1 ∧ (m*q+1).Prime at H'
    have hm : 0<m := hw.1 _ (List.mem_cons_self ..)
    have hm' : 2≤m := by
      by_contra HH
      have E : m=1 := by omega
      rw [E,one_mul] at H'
      obtain ⟨k,hk⟩:=H.2.odd_of_ne_two (by omega)
      have hd : 2∣q+1 := ⟨k+1,by omega⟩
      rcases (Nat.dvd_prime H'.2).mp hd with H₂|H₂ <;> omega
    have Htail : cutoffPrimeWord Y (m*q+1) w := by
      refine ⟨fun a ha=>hw.1 a (List.mem_cons_of_mem _ ha),fun i hi=>?_⟩
      have H := hw.2 (i+1) (by simp; omega)
      simpa only [List.take_succ_cons,readPrimePath] using H
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hm'
    · exact ih _ Htail a ha

theorem pratt_word_prefix_le_end (q : ℕ) (w : List ℕ) (hM : ∀ m∈w,2≤m) (i : ℕ) :
    readPrimePath q (w.take i)≤readPrimePath q w := by
  conv_rhs => arg 2; rw [←List.take_append_drop i w]
  rw [readPrimePath_append]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^(w.drop i).length)).trans
    (primePath_doubling (w.drop i) _ (fun a ha=>hM a (List.mem_of_mem_drop ha)))

/-- True cutoff-height top primes fall in one of the exact two mass
    budget cases. In the bad case the remaining first step is arbitrary
    and all subsequent vertices are genuinely good. -/
theorem pratt_cutoff_word_bad_or_good (Y M J p : ℕ) (G : ℕ→Prop)
    (hY : 3≤Y) (hp : p.Prime) (hpY : Y≤p) (hpM : p≤M)
    (hJ : J≤cutoffHeight Y p) :
    (∃ q w, Y≤q ∧ q≤M ∧ G q ∧ prattGoodPath G q w ∧
        w∈prattFinitePrimeWords M q ∧ readPrimePath q w=p ∧ J≤w.length) ∨ ¬G p ∨
    (∃ q m : ℕ,∃ v : List ℕ,Y≤q ∧ q≤M ∧ q.Prime ∧ ¬G q ∧ 2≤m ∧ m≤M ∧
       G (m*q+1) ∧ prattGoodPath G (m*q+1) v ∧ v∈prattFinitePrimeWords M (m*q+1) ∧
       readPrimePath (m*q+1) v=p) := by
  obtain ⟨q,w,hw,hEnd,hLen⟩:=(cutoff_height_ge_iff_actual_word Y p J hp hpY).mp hJ
  have hM := pratt_cutoff_word_two Y q w hY hw
  have Hbound (i : ℕ) : readPrimePath q (w.take i)≤M :=
    (pratt_word_prefix_le_end q w hM i).trans (hEnd ▸ hpM)
  have hFinite := pratt_finite_prime_words_mem M q w
    (by have HQ := hw.2 0 (by omega); change Y≤q ∧ q.Prime at HQ; omega) hM
    (fun i hi=>(hw.2 i hi).2) (hEnd ▸ hpM)
  rcases pratt_literal_last_bad_cut G q w hM with HG|HB|⟨i,hi,m,v,hm,hBad,hGood,hW⟩
  · exact Or.inl ⟨q,w,(hw.2 0 (by omega)).1,Hbound 0,HG.2 0 (by omega),HG,hFinite,hEnd,hLen⟩
  · exact Or.inr (Or.inl (hEnd ▸ HB))
  · right
    right
    let r := readPrimePath q (w.take i)
    have HE : readPrimePath (m*r+1) v=p := by
      conv_rhs => rw [←hEnd,hW,readPrimePath_append,readPrimePath]
    have hmM : m≤M :=
      (pratt_word_multiplier_le_endpoint q w
        (by have HQ := (hw.2 0 (by omega)).2; change q.Prime at HQ; exact HQ.pos)
        hM m (by rw [hW]; exact List.mem_append_right _ (List.mem_cons_self ..))).trans (hEnd ▸ hpM)
    have HR (j : ℕ) (hj : j≤v.length) : (readPrimePath (m*r+1) (v.take j)).Prime := by
      have Hlen : (w.take i).length=i := by rw [List.length_take,Nat.min_eq_left hi.le]
      have HW : w.length=i+1+v.length := by
        conv_lhs => rw [hW,List.length_append,Hlen,List.length_cons]
        omega
      have HP := (hw.2 (i+1+j) (by omega)).2
      have Hcut : w.take (i+1+j)=w.take i++m::v.take j := by
        conv_lhs => arg 2; rw [hW]
        rw [List.take_append_eq_append_take,List.take_of_length_le (by rw [Hlen]; omega),Hlen,
          show i+1+j-i=j+1 by omega,List.take_succ_cons]
      rwa [Hcut,readPrimePath_append,readPrimePath] at HP
    refine ⟨r,m,v,(hw.2 i hi.le).1,Hbound i,(hw.2 i hi.le).2,hBad,hm,hmM,
      hGood.2 0 (by omega),hGood,pratt_finite_prime_words_mem M _ v (by omega) hGood.1 HR
        (HE ▸ hpM),HE⟩

#print axioms pratt_cutoff_word_bad_or_good
end
end Pratt
