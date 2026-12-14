import Suite.PrattResumeCutoffBadOrGood

namespace Pratt
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_given_cutoff_word_bad_or_good (Y M p q : ℕ) (G : ℕ→Prop) (w : List ℕ)
    (hY : 3≤Y) (hpM : p≤M) (hw : cutoffPrimeWord Y q w) (hEnd : readPrimePath q w=p) :
    (G q ∧ prattGoodPath G q w ∧ w∈prattFinitePrimeWords M q) ∨ ¬G p ∨
    (∃ q' m : ℕ,∃ v : List ℕ,Y≤q' ∧ q'≤M ∧ q'.Prime ∧ ¬G q' ∧ 2≤m ∧ m≤M ∧
       G (m*q'+1) ∧ prattGoodPath G (m*q'+1) v ∧ v∈prattFinitePrimeWords M (m*q'+1) ∧
       readPrimePath (m*q'+1) v=p) := by
  have hM := pratt_cutoff_word_two Y q w hY hw
  have Hbound (i : ℕ) : readPrimePath q (w.take i)≤M :=
    (pratt_word_prefix_le_end q w hM i).trans (hEnd ▸ hpM)
  have hFinite := pratt_finite_prime_words_mem M q w
    (by have HQ := hw.2 0 (by omega); change Y≤q ∧ q.Prime at HQ; omega) hM
    (fun i hi=>(hw.2 i hi).2) (hEnd ▸ hpM)
  rcases pratt_literal_last_bad_cut G q w hM with HG|HB|⟨i,hi,m,v,hm,hBad,hGood,hW⟩
  · exact Or.inl ⟨HG.2 0 (by omega),HG,hFinite⟩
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

#print axioms pratt_given_cutoff_word_bad_or_good
end
end Pratt
