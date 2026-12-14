import Suite.GlueSeedExtremeRecurrence
import Suite.GlueSeedSeparation

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

abbrev IX (n : ℕ) := Fin (n+1)
abbrev MX (n : ℕ) := Matrix (IX n ⊕ IX n) (IX n ⊕ IX n) ℂ

private def idx (n i : ℕ) : IX n := ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
private theorem idx_val (n i : ℕ) (h : i ≤ n) : (idx n i).val = i :=
  Nat.mod_eq_of_lt (by omega)

private theorem idx_self (n : ℕ) (i : IX n) : idx n i.val = i := by
  apply Fin.ext
  exact idx_val _ _ (by have := i.isLt; omega)

private theorem shift_mulVec_zero_first (n : ℕ) (z : IX n → ℂ) :
    (shift n *ᵥ z) 0 = 0 := by
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  have h : ¬ 0=j.val+1 := by omega
  simp [shift_apply,h]

private theorem adj_idx (n i : ℕ) (hi : i ≤ n) (z : IX n → ℂ) :
    ((shift n)ᴴ *ᵥ z) (idx n i) =
      if i < n then z (idx n (i+1)) else 0 := by
  split_ifs with hn
  · let j : Fin n := ⟨i,hn⟩
    have h1 : idx n i = j.castSucc := by apply Fin.ext; exact idx_val _ _ hi
    have h2 : idx n (i+1) = j.succ := by
      apply Fin.ext; exact idx_val _ _ (by omega)
    rw [h1,h2,adj_shift_mulVec_prev]
  · have h : idx n i = Fin.last n := by
      apply Fin.ext
      rw [idx_val _ _ hi]
      change i=n
      omega
    rw [h,adj_shift_mulVec_last]

private theorem forward_idx (n i : ℕ) (hi : i ≤ n) (z : IX n → ℂ) :
    (shift n *ᵥ z) (idx n i) =
      if 0 < i then z (idx n (i-1)) else 0 := by
  split_ifs with hn
  · let j : Fin n := ⟨i-1,by omega⟩
    have h1 : idx n i = j.succ := by
      apply Fin.ext; rw [idx_val _ _ hi]; change i=i-1+1; omega
    have h2 : idx n (i-1) = j.castSucc := by
      apply Fin.ext; exact idx_val _ _ (by omega)
    rw [h1,h2,shift_mulVec_succ]
  · have h : idx n i = 0 := by
      apply Fin.ext; rw [idx_val _ _ hi]; change i=0; omega
    rw [h,shift_mulVec_zero_first]

private theorem u_idx (n i : ℕ) (hi : i ≤ n) : uCol n (idx n i) () = edgeU n i := by
  have hz : idx n i = 0 ↔ i=0 := by
    rw [Fin.ext_iff, idx_val _ _ hi]; rfl
  have hl : idx n i = Fin.last n ↔ i=n := by
    rw [Fin.ext_iff, idx_val _ _ hi]; rfl
  simp [uCol,edgeU,hz,hl]

private theorem v_idx (n i : ℕ) (hi : i ≤ n) : vCol n (idx n i) () = edgeV n i := by
  have hz : idx n i = 0 ↔ i=0 := by
    rw [Fin.ext_iff, idx_val _ _ hi]; rfl
  have hl : idx n i = Fin.last n ↔ i=n := by
    rw [Fin.ext_iff, idx_val _ _ hi]; rfl
  simp [vCol,edgeV,hz,hl]

private theorem column_in_range {I : Type*} [Fintype I] [DecidableEq I]
    (Z : Matrix I I ℂ) (j : I) :
    (fun i => Z i j) ∈ LinearMap.range Z.mulVecLin := by
  apply LinearMap.mem_range.mpr
  exact ⟨Pi.single j 1, Matrix.mulVec_single_one _ _⟩

private theorem pt_smul {I : Type*} (c : ℂ) (Z : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    ptFirst (c • Z) = c • ptFirst Z := by ext (i|i) (j|j) <;> rfl
private theorem pt_sub {I : Type*} (Z W : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    ptFirst (Z-W) = ptFirst Z-ptFirst W := by ext (i|i) (j|j) <;> rfl

/-- Full support rigidity, in every original dimension, over the complex
matrices. No low-rank separability theorem is used. -/
theorem shift_seed_support_rigidity (n : ℕ) (hn : 3 ≤ n)
    (Z : MX n) (hZ : Z.IsHermitian)
    (hX : LinearMap.range Z.mulVecLin ≤
      LinearMap.range (seed (shift n) (uCol n)).mulVecLin)
    (hY : LinearMap.range (ptFirst Z).mulVecLin ≤
      LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin) :
    ∃ c : ℂ, star c = c ∧ Z = c • seed (shift n) (uCol n) := by
  classical
  let A (i j : ℕ) := Z (.inl (idx n i)) (.inl (idx n j))
  let B (i j : ℕ) := Z (.inr (idx n i)) (.inl (idx n j))
  have hs (i j : IX n ⊕ IX n) : star (Z j i) = Z i j := congrFun (congrFun hZ i) j
  have first (j : IX n ⊕ IX n) := (shift_range_first n _).mp (hX (column_in_range Z j))
  have second (j : IX n ⊕ IX n) := (shift_range_transposed n (by omega) _).mp
    (hY (column_in_range (ptFirst Z) j))
  choose p hp using first
  choose q hq using second
  have L (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      B i j = (if i < n then A (i+1) j else 0) + edgeU n i * p (.inl (idx n j)) := by
    have h := hp (.inl (idx n j)) (idx n i)
    rwa [adj_idx _ _ hi, u_idx _ _ hi] at h
  have R (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      B i j = (if 0 < j then A i (j-1) else 0) +
        edgeV n j * star (q (.inl (idx n i))) := by
    have h := hq (.inl (idx n i)) (idx n j)
    rw [forward_idx _ _ hj, v_idx _ _ hj] at h
    have hh := congrArg star h
    change star (Z (.inl (idx n j)) (.inr (idx n i))) =
      star ((if 0 < j then A (j-1) i else 0) +
        edgeV n j * q (.inl (idx n i))) at hh
    have hv : star (edgeV n j) = edgeV n j := by
      unfold edgeV
      split_ifs <;> norm_num [star_div₀]
    rw [hs,star_add,star_mul',hv] at hh
    by_cases hj0 : 0 < j
    · rw [if_pos hj0, hs (.inl (idx n i)) (.inl (idx n (j-1)))] at hh
      simpa only [if_pos hj0] using hh
    · simpa only [if_neg hj0,star_zero] using hh
  have C (i j : ℕ) (hi : 0 < i) (hin : i < n) (hj : j ≤ n) :
      star (B j (i+1)) = B (i-1) j := by
    have h1 := hp (.inr (idx n j)) (idx n i)
    have h2 := hq (.inr (idx n j)) (idx n i)
    rw [adj_idx _ _ (by omega),u_idx _ _ (by omega),if_pos hin] at h1
    rw [forward_idx _ _ (by omega),v_idx _ _ (by omega),if_pos hi] at h2
    have hu : edgeU n i=0 := by simp [edgeU,hi.ne',hin.ne]
    have hv : edgeV n i=0 := by simp [edgeV,hi.ne',hin.ne]
    rw [hu,zero_mul,add_zero] at h1
    rw [hv,zero_mul,add_zero] at h2
    change Z (.inr (idx n i)) (.inr (idx n j)) =
      Z (.inl (idx n (i+1))) (.inr (idx n j)) at h1
    change Z (.inr (idx n i)) (.inr (idx n j)) = B (i-1) j at h2
    rw [hs]
    exact h1.symm.trans h2
  obtain ⟨hA,hp0⟩ := shift_extreme_first_blocks n hn A B
    (fun j => p (.inl (idx n j))) (fun i => star (q (.inl (idx n i))))
    (fun i j _ _ => hs _ _) L R C
  let c := A 0 0
  have hc : star c=c := hs _ _
  have top (i j : IX n) : Z (.inl i) (.inl j) = (c • seed (shift n) (uCol n)) (.inl i) (.inl j) := by
    have ha := hA i.val j.val (by have := i.isLt; omega) (by have := j.isLt; omega)
    dsimp [A] at ha
    rw [idx_self,idx_self] at ha
    simpa [c, seed, Matrix.one_apply, Fin.ext_iff, Matrix.smul_apply, smul_eq_mul, mul_ite]
      using ha
  have left (i j : IX n) : Z (.inr i) (.inl j) = (c • seed (shift n) (uCol n)) (.inr i) (.inl j) := by
    have hi : i.val ≤ n := by have := i.isLt; omega
    have hj : j.val ≤ n := by have := j.isLt; omega
    have hh := L i.val j.val hi hj
    rw [hp0 j.val hj,mul_zero,add_zero] at hh
    dsimp [B] at hh
    rw [idx_self,idx_self] at hh
    change _ = c * (shift n)ᴴ i j
    rw [Matrix.conjTranspose_apply,shift_apply]
    by_cases he : i.val < n
    · rw [if_pos he,hA (i.val+1) j.val (by omega) hj] at hh
      rw [hh]
      by_cases eq : i.val+1=j.val
      · rw [if_pos eq,if_pos eq.symm,star_one,mul_one]
      · rw [if_neg eq,if_neg (Ne.symm eq),star_zero,mul_zero]
    · rw [if_neg he] at hh
      rw [hh]
      have hq : j.val ≠ i.val+1 := by omega
      simp [hq]
  have ZseedH : (c • seed (shift n) (uCol n)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,hc]
    exact congrArg (fun M : MX n => c • M) (shift_seed_ppt_birank n hn).1.isHermitian
  have right (i j : IX n) : Z (.inl i) (.inr j) = (c • seed (shift n) (uCol n)) (.inl i) (.inr j) := by
    rw [← hs (.inl i) (.inr j), left]
    exact congrFun (congrFun ZseedH (.inl i)) (.inr j)
  have bottom (i j : IX n) : Z (.inr i) (.inr j) = (c • seed (shift n) (uCol n)) (.inr i) (.inr j) := by
    let D := Z - c • seed (shift n) (uCol n)
    have dh1 (j : IX n) : (fun i => D i (.inr j)) ∈
        LinearMap.range (seed (shift n) (uCol n)).mulVecLin := by
      have hh := (LinearMap.range (seed (shift n) (uCol n)).mulVecLin).sub_mem
        (hX (column_in_range Z (.inr j)))
        ((LinearMap.range _).smul_mem c (column_in_range _ (.inr j)))
      exact hh
    have dh2 (j : IX n) : (fun i => ptFirst D i (.inr j)) ∈
        LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin := by
      rw [show ptFirst D = ptFirst Z - c • ptFirst (seed (shift n) (uCol n)) by
        simp [D,pt_sub,pt_smul]]
      exact (LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin).sub_mem
        (hY (column_in_range (ptFirst Z) (Sum.inr j)))
        ((LinearMap.range (ptFirst (seed (shift n) (uCol n))).mulVecLin).smul_mem c
          (column_in_range (ptFirst (seed (shift n) (uCol n))) (Sum.inr j)))
    obtain ⟨a,he⟩ := (shift_range_first n _).mp (dh1 j)
    obtain ⟨b,hf⟩ := (shift_range_transposed n (by omega) _).mp (dh2 j)
    have du : (fun i => D i (.inr j)) ∘ Sum.inl = 0 := by
      funext i
      exact sub_eq_zero.mpr (right i j)
    have dv : (fun i => ptFirst D i (.inr j)) ∘ Sum.inl = 0 := by
      funext i
      exact sub_eq_zero.mpr (left i j)
    rw [du,Matrix.mulVec_zero] at he
    rw [dv,Matrix.mulVec_zero] at hf
    have same (i : IX n) : uCol n i () * a = vCol n i () * b :=
      (by simpa only [Pi.zero_apply,zero_add] using (he i).symm.trans (hf i))
    have hn0 : (0 : IX n) ≠ Fin.last n := by
      intro h; have hh := congrArg Fin.val h; change 0=n at hh; omega
    have e0 := same 0
    have en := same (Fin.last n)
    simp [uCol,vCol,hn0,hn0.symm] at e0 en
    have ha0 : a=0 := by linear_combination (5:ℂ)/4*en-(3:ℂ)/4*e0
    have hd : D (.inr i) (.inr j)=0 := by simpa [ha0] using he i
    exact sub_eq_zero.mp hd
  refine ⟨c,hc,?_⟩
  ext (i|i) (j|j)
  · exact top i j
  · exact right i j
  · exact left i j
  · exact bottom i j

/-- Every PPT decomposition of the original shift seed is proportional.
This proves extremality in the full complex PPT cone for all N≥4. -/
theorem shift_seed_extreme_ray (n : ℕ) (hn : 3 ≤ n) (Y Z : MX n)
    (hs : Y+Z=seed (shift n) (uCol n))
    (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hYt : (ptFirst Y).PosSemidef) (hZt : (ptFirst Z).PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • seed (shift n) (uCol n) := by
  have hX := seed_summand_range _ _ _ (u_leftInv n) _ _ hY hZ hs
  have hf := seed_pt_formula _ _ _ (shift_balance n (by omega))
  have hadd : ptFirst (Y+Z)=ptFirst Y+ptFirst Z := by ext (i|i) (j|j) <;> rfl
  have hP := congrArg ptFirst hs
  rw [hadd,hf] at hP
  have hT := seed_summand_range _ _ _ (v_leftInv n) _ _ hYt hZt hP
  rw [← hf] at hT
  obtain ⟨c,hc,hr⟩ := shift_seed_support_rigidity n hn Y hY.isHermitian hX hT
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp hc
  refine ⟨r,?_ ,hr⟩
  have hh := hY.2 (Pi.single (Sum.inl (0 : IX n)) 1)
  simp only [← Pi.single_star, star_one, Matrix.mulVec_single_one, single_dotProduct,
    Matrix.transpose_apply, one_mul] at hh
  rw [hr] at hh
  have he : ((r:ℂ) • seed (shift n) (uCol n)) (.inl 0) (.inl 0) = (r:ℂ) := by
    simp [seed]
  rw [he] at hh
  exact_mod_cast hh

#print axioms shift_seed_support_rigidity
#print axioms shift_seed_extreme_ray
end LeanSuite.GlueSeed
