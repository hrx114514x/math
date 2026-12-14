import Suite.RankV10CDSatelliteScalar
import Suite.RankV10CDTailScalar
import Suite.RankV10PSDGramSummandPullback

namespace PPTRank.CDChain
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 1600000

theorem scalar_from_three_blocks {N : ℕ} (H : Full N) (hH : H.IsHermitian)
    (hS : Separated H) (c : ℂ) (hM : mid H=c • (1:Mid N))
    (hSat : sat H=c • (1:End)) (hTail : tailBlock H=c • (1:End)) :
    H=c • (1:Full N) := by
  apply Matrix.ext
  intro i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · have e := congrFun (congrFun hM i) j
    simpa [mid,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using e
  · simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using hS.1 i (.inl j)
  · simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using hS.1 i (.inr j)
  · simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using hS.2.1 (.inl i) j
  · have e := congrFun (congrFun hSat i) j
    simpa [sat,sRow,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using e
  · have e := block_H_flip hH (hS.2.2 j i)
    simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using e
  · simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using hS.2.1 (.inr i) j
  · simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using hS.2.2 i j
  · have e := congrFun (congrFun hTail i) j
    simpa [tailBlock,tRow,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using e

/-- Full arbitrary-size rigidity of supported positive CD
perturbations, in their actual Gram coordinates: all three blocks
are the same nonnegative scalar in both orientations. -/
theorem literal_CD_supported_perturbations_scalar {N : ℕ} (hN : 2≤N) (H G : Full N)
    (hH : H.PosSemidef) (hG : G.PosSemidef)
    (eq : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N) :
    ∃ r : ℝ,0≤r ∧ H=(r:ℂ) • (1:Full N) ∧ G=(r:ℂ) • (1:Full N) := by
  obtain ⟨sH,sG,mH,mG⟩ := literal_CD_supported_both_separated_mid hN H G hH hG eq
  let c := (H*ᵥcol0Start N) (sRow 0)
  change mid H=c • (1:Mid N) at mH
  change mid G=c • (1:Mid N) at mG
  obtain ⟨S,Sp⟩ := literal_CD_satellites_scalar hN H G hH.isHermitian hG.isHermitian sH sG c mH mG eq
  obtain ⟨T,Tp⟩ := literal_CD_tail_scalar hN H G hH.isHermitian hG.isHermitian sH sG c mH mG eq
  have X := scalar_from_three_blocks H hH.isHermitian sH c mH S T
  have Xp := scalar_from_three_blocks G hG.isHermitian sG c mG Sp Tp
  have hc : 0≤c := by
    rw [X,Matrix.smul_one_eq_diagonal,Matrix.posSemidef_diagonal_iff] at hH
    exact hH (sRow 0)
  have r := Complex.nonneg_iff.mp hc
  have realc : (c.re:ℂ)=c := by
    apply Complex.ext
    · simp
    · simpa using r.2
  exact ⟨c.re,r.1,by rw [realc,X],by rw [realc,Xp]⟩

/-- Only the actual general Gram geometry remains for cone extremality:
a true right inverse of the constructed factor and its exact
partial-transpose invariance. Both are concrete matrix facts. -/
theorem literal_CD_extreme_from_geometry {N : ℕ} (hN : 2≤N)
    (R₀ : Matrix (In N) (R N) ℂ) (hR : CD N*R₀=1)
    (hPT : partialFirst ((CD N)ᴴ*CD N)=(CD N)ᴴ*CD N) :
    ∀ Y Z : Matrix (In N) (In N) ℂ, Y+Z=(CD N)ᴴ*CD N→
      Y.PosSemidef→(partialFirst Y).PosSemidef→Z.PosSemidef→(partialFirst Z).PosSemidef→
      ∃ r : ℝ,0≤r∧Y=(r:ℂ) • ((CD N)ᴴ*CD N) := by
  intro Y Z e y yp z zp
  have ep : partialFirst Y+partialFirst Z=(CD N)ᴴ*CD N := by
    change partialFirst (Y+Z)=(CD N)ᴴ*CD N
    rw [e,hPT]
  obtain ⟨hH,x⟩ := psd_gram_summand_pullback_from_right_inverse (CD N) R₀ hR Y Z e y z
  obtain ⟨hG,xp⟩ := psd_gram_summand_pullback_from_right_inverse (CD N) R₀ hR _ _ ep yp zp
  let H := R₀ᴴ*Y*R₀
  let G := R₀ᴴ*(partialFirst Y)*R₀
  have ex : partialFirst ((CD N)ᴴ*H*CD N)=(CD N)ᴴ*G*CD N := by
    change partialFirst ((CD N)ᴴ*(R₀ᴴ*Y*R₀)*CD N)=_
    rw [←x,xp]
  obtain ⟨r,hr,HH,_⟩ := literal_CD_supported_perturbations_scalar hN H G hH hG ex
  refine ⟨r,hr,?_⟩
  change Y=(CD N)ᴴ*H*CD N at x
  rw [x,HH]
  simp [Matrix.mul_smul,Matrix.smul_mul]

end PPTRank.CDChain

#print axioms PPTRank.CDChain.literal_CD_supported_perturbations_scalar

#print axioms PPTRank.CDChain.literal_CD_extreme_from_geometry

