import Suite.RankV10CDLiteralShape
import Suite.RankV10CDPartialFirstZeroColumn

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500

theorem form_axis {N : ℕ} (H : Full N) (r : R N) (b : R N→ℂ) :
    form H (axis r) b=(H*ᵥb) r := form_single_left H r b

theorem form_add_first {N : ℕ} (H : Full N) (u v w : R N→ℂ) :
    form H (u+v) w=form H u w+form H v w := by
  simp only [form,Pi.add_apply,star_add,add_mul,Finset.sum_add_distrib]

theorem form_smul_first {N : ℕ} (H : Full N) (c : ℂ) (u w : R N→ℂ) :
    form H (c • u) w=star c * form H u w := by
  simp only [form,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem literal_CD_zero_cross {N : ℕ} (H G : Full N)
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N)
    (hp : ((CD N)ᴴ*G*CD N).PosSemidef) {a : Fin 5} {b : Second N}
    (hz : cdm N a b=0) (s : Fin 5) (w : Second N) :
    form H (cdm N a w) (cdm N s b)=0 := by
  have z := partial_first_supported_zero_column_cross (CD N) H G eq hp a b
    (fun r=>congrFun hz r) s w
  rw [actual_matrix_form_eq] at z
  exact z

/-- CD's original off-block vanishing in the supported Hermitian
perturbation, obtained from its literal zero columns and the finite
prefix and tail generators. N=n−3, hence the genuine case has N≥2. -/
theorem literal_CD_separated {N : ℕ} (hN : 2≤N) (H G : Full N)
    (hH : H.IsHermitian)
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N)
    (hp : ((CD N)ᴴ*G*CD N).PosSemidef) : Separated H := by
  let f : Fin N := ⟨0,by omega⟩
  let k : Fin N := ⟨1,by omega⟩
  have ff : f.val=0 := rfl
  have kk : k.val=1 := rfl
  have flip {u v : R N} (h : H u v=0) : H v u=0 := by
    have e := congrFun (congrFun hH v) u
    change star (H u v)=H v u at e
    simpa only [h,star_zero] using e.symm
  have satellite {b : Second N} (hb0 : b≠none)
      (hb1 : ∀ i : Fin N,i.val=0→b≠secMid i) (a : Fin 5) (s : Fin 3) :
      (H*ᵥcdm N a b) (sRow s)=0 := by
    obtain ⟨z3,z4⟩ := sat_same_nonprefix_zero b hb0 hb1
    let v := cdm N a b
    have t1 := literal_CD_zero_cross H G eq hp z3 a none
    have t1f := t1
    rw [sat_one,form_axis] at t1
    have t2 := literal_CD_zero_cross H G eq hp z4 a none
    rw [sat_two,form_smul_first,form_axis] at t2
    have t2' : (H*ᵥv) (sRow 2)=0 :=
      (mul_eq_zero.mp t2).resolve_left (by norm_num)
    have t0 := literal_CD_zero_cross H G eq hp z3 a (secMid f)
    have z := congrArg (fun u=>form H u v) (sat_zero_add f ff)
    change form H (cdm N 3 (secMid f)+cdm N 3 none) v = form H (axis (sRow 0)) v at z
    rw [form_add_first,form_axis] at z
    change form H (cdm N 3 (secMid f)) v=0 at t0
    change form H (cdm N 3 none) v=0 at t1f
    rw [t0,t1f,zero_add] at z
    have t1' : (H*ᵥv) (sRow 1)=0 := t1
    fin_cases s
    · exact z.symm
    · exact t1'
    · exact t2'
  have tailNZ (j : Fin 2) : (secLast j : Second N)≠none := by simp [secLast]
  have tailNM (j : Fin 2) (i : Fin N) (_ : i.val=0) :
      (secLast j : Second N)≠secMid i := by simp [secLast,secMid]
  have SL (s : Fin 3) (i : Fin N) (hi : i≠f) : H (sRow s) (.inl i)=0 := by
    have h := satellite (b:=secMid i) (by simp [secMid])
      (fun j hj h=>by
        have ee : i=j := by simpa [secMid] using h
        apply hi
        apply Fin.ext
        rw [ee,hj,ff]) 0 s
    rw [cd0_middle_basis,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at h
    exact h
  have ST (s t : Fin 3) : H (sRow s) (tRow t)=0 := by
    have z0 := satellite (tailNZ 0) (tailNM 0) 1 s
    have z1 := satellite (tailNZ 1) (tailNM 1) 1 s
    have z2 := satellite (tailNZ 0) (tailNM 0) 2 s
    rw [tail_first,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at z0
    rw [tail_second,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at z1
    rw [tail_third,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at z2
    fin_cases t <;> assumption
  have SL0 (s : Fin 3) : H (sRow s) (.inl f)=0 := by
    have z := satellite (b:=secMid k) (by simp [secMid])
      (fun i hi hz=>by
        have e : k=i := by simpa [secMid] using hz
        exact (by omega : k.val≠i.val) (congrArg Fin.val e)) 2 s
    have ek : cdm N 2 (secMid k) = col2Mid literalTailMid k := by rfl
    rw [ek] at z
    change (∑ r : R N,H (sRow s) r*col2Mid literalTailMid k r)=0 at z
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at z
    have ST' (t : Fin 3) : H (sRow s) (.inr (.inr t))=0 := ST s t
    simp only [col2Mid,kk,show (1:ℕ)≠0 by decide,and_false,if_false,mul_zero,
      ST',zero_mul,Finset.sum_const_zero,zero_add,add_zero] at z
    rw [Finset.sum_eq_single f] at z
    · have hp : path N f k=1 := by simp [path,ff,kk]
      rwa [hp,mul_one] at z
    · intro i _ hi
      rw [SL s i hi,zero_mul]
    · simp
  have HSL (s : Fin 3) (i : Fin N) : H (sRow s) (.inl i)=0 := by
    by_cases e : i=f
    · rw [e]; exact SL0 s
    · exact SL s i e
  have LT (i : Fin N) (t : Fin 3) : H (.inl i) (tRow t)=0 := by
    have h0 := literal_CD_zero_cross H G eq hp (cd0_tail_zero (N:=N) 0) 1 (secMid i)
    have h1 := literal_CD_zero_cross H G eq hp (cd0_tail_zero (N:=N) 1) 1 (secMid i)
    have h2 := literal_CD_zero_cross H G eq hp (cd0_tail_zero (N:=N) 0) 2 (secMid i)
    rw [cd0_middle_basis,tail_first,form_axis,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at h0
    rw [cd0_middle_basis,tail_second,form_axis,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at h1
    rw [cd0_middle_basis,tail_third,form_axis,axis,Matrix.mulVec_single_one,Matrix.transpose_apply] at h2
    fin_cases t <;> assumption
  refine ⟨?_,?_,fun t s=>flip (ST s t)⟩
  · intro i s
    rcases s with s|t
    · exact flip (HSL s i)
    · exact LT i t
  · intro s i
    rcases s with s|t
    · exact HSL s i
    · exact flip (LT i t)

/-- All off-block zeros and the complete middle scalar block follow
from the actual two positive supported Gram orientations. -/
theorem literal_CD_supported_both_separated_mid {N : ℕ} (hN : 2≤N) (H G : Full N)
    (hH : H.PosSemidef) (hG : G.PosSemidef)
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N) :
    Separated H ∧ Separated G ∧
      let c := (H*ᵥcol0Start N) (sRow 0)
      mid H=c • (1:Mid N) ∧ mid G=c • (1:Mid N) := by
  have hinv (X : Matrix (In N) (In N) ℂ) : partialFirst (partialFirst X)=X := by
    ext i j
    rfl
  have eq' : partialFirst ((CD N)ᴴ*G*CD N)=(CD N)ᴴ*H*CD N := by rw [←eq,hinv]
  have A := literal_CD_separated hN H G hH.isHermitian eq (hG.conjTranspose_mul_mul_same (CD N))
  have B := literal_CD_separated hN G H hG.isHermitian eq' (hH.conjTranspose_mul_mul_same (CD N))
  refine ⟨A,B,?_⟩
  rw [CD_as_literal02] at eq
  exact literal_cd02_scalar_middle (cdm N) H G A B eq

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_CD_zero_cross
#print axioms PPTRank.CDChain.literal_CD_separated

#print axioms PPTRank.CDChain.literal_CD_supported_both_separated_mid

