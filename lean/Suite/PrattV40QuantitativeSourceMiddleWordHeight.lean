import Suite.PrattV40QuantitativeSourceMiddleLastLabels
import Suite.PrattResumePressureActualCutCrossing
import Suite.PrattV40QuantitativeFixedLongUniformPower

namespace QuantitativePratt
open Classical

/-- A lower word that avoids the red terminal set has only its
short low prefix, the one crossing, and fewer than H middle links. -/
theorem source_word_below_Y_length_of_not_red (T Y H : ℕ) (hT : 2≤T)
    (w : List ℕ) (hW : Pratt.cutoffPrimeWord 2 2 w)
    (hEnd : Pratt.readPrimePath 2 w≤Y)
    (hRed : Pratt.readPrimePath 2 w∉sourceMiddleLastLabels T Y H) :
    w.length≤Nat.log 2 T+H+1 := by
  let p := Pratt.readPrimePath 2 w
  have hp : p.Prime := by
    have h := (hW.2 w.length le_rfl).2
    rwa [List.take_length] at h
  by_cases hSmall : p≤T
  · have Hh := (Pratt.pratt_exact_height_word_iff p w.length hp).mpr ⟨2,w,hW,rfl,rfl⟩
    have Hlog := Pratt.height_le_log p hp
    exact (Hh.trans (Hlog.trans (Nat.log_mono_right (b:=2) hSmall))).trans (by omega)
  · have hP : T+1≤p := by dsimp [p] at *; omega
    obtain ⟨j,⟨hj,hLo,hHi⟩,_⟩ := Pratt.pratt_actual_cut_crossing (Y:=T+1) hW (by omega) hP
    let q := Pratt.readPrimePath 2 (w.take (j+1))
    let u := w.drop (j+1)
    obtain ⟨hPrefix,hSuffix,HE,HH⟩ := Pratt.pratt_exact_word_cut hW (j+1) (by omega)
    have hqT : T<q := by dsimp [q]; omega
    have hqP : q.Prime := (hW.2 _ (by omega)).2
    have hqY : q≤Y := (Pratt.pratt_read_prefix_monotone hW (show j+1≤w.length by omega)).trans
      (by simpa only [List.take_length] using hEnd)
    have hPre : j≤Nat.log 2 T := by
      obtain ⟨_,_,_,hHJ⟩ := Pratt.pratt_exact_word_cut hW j hj.le
      have hPrime := (hW.2 j hj.le).2
      refine hHJ.trans ((Pratt.height_le_log _ hPrime).trans (Nat.log_mono_right (b:=2) ?_))
      omega
    have hSuffixM (m : ℕ) (hm : m∈u) : 2≤m :=
      source_all_positive_prime_word_gt_two q (lt_of_le_of_lt hT hqT) u
        hSuffix.1 (fun i hi=>(hSuffix.2 i hi).2) m hm
    by_contra! hLong
    have HU : H≤u.length := by
      dsimp [u]
      rw [List.length_drop]
      omega
    have hActual : Pratt.readPrimePath q u ∈ sourceMiddleLastLabels T Y H :=
      source_middle_last_labels_mem T Y H q u hqP hqT hqY HU hSuffixM
        (fun i hi=>(hSuffix.2 i hi).2) (HE.symm ▸ hEnd)
    exact hRed (HE ▸ hActual)

#print axioms source_word_below_Y_length_of_not_red
end QuantitativePratt
