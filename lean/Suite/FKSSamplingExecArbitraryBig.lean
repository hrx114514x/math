import Suite.FKSSamplingExecAnyBasic
import Suite.FKSSamplingOuterMixture
import Suite.FKSSamplingExecutableActualBits
import Suite.FKSSamplingActualBitLaw

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5700000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingExecSpliceLists (ed : E→Finset V) (n : ℕ) :
    List ((E→ℚ)×ℚ) → Option (List (ℚ×List (SamplingAtom E)))
  | [] => some []
  | a::As =>
    match samplingExecAnyBasic ed n a.1,samplingExecSpliceLists ed n As with
    | some L,some R => some ((a.2,L)::R)
    | _,_ => none

/-- The outer law consists of explicitly scaled and concatenated basic
laws, not an assumed convex-extension oracle. This theorem handles
arbitrary rational fractional matchings with all ranks at least two. -/
theorem sampling_exec_arbitrary_big_correct
    (n : ℕ) (hn : 2≤n)
    (ed : E→Finset V) (q : E→ℚ) (cols : List E) (verts : List V)
    (hCols : ∀ e,e∈cols) (hNodup : cols.Nodup) (hVerts : ∀ v,v∈verts)
    (hE : Fintype.card E≤n) (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hq : Feasible ed (fun e=>(q e:ℝ))) :
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    let M := (samplingBasicDenominatorBound V E).toNat
    let G := (2^(B*N)*samplingAllRankDen n)
    ∃ (Atoms : List ((E→ℚ)×ℚ)) (Ls : List (ℚ×List (SamplingAtom E))) (C K : ℕ),
      samplingExecFractionalDecompose ed cols verts q=some Atoms ∧
      samplingExecSpliceLists ed n Atoms=some Ls ∧
      Atoms.length≤Fintype.card E+1 ∧ Atoms.length=Ls.length ∧
      0<C ∧ C≤M^(Fintype.card E) ∧ 0<K ∧ K≤M^(Fintype.card E+1) ∧
      SamplingListProbability ed (samplingSpliceLists Ls) ∧
      (samplingSpliceLists Ls).length≤(Fintype.card E+1)*(1+N+n+n*n) ∧
      (∀ e,listSampleMarginal e (samplingSpliceLists Ls)=rationalDiscount (ed e).card*q e) ∧
      ∀ a∈samplingSpliceLists Ls,denominatorGrid ((samplingInputDen q*C)*(G*K)) a.1 := by
  classical
  intro N B M G
  let D := samplingInputDen q
  let U := 1+N+n+n*n
  have hM : (M:ℤ)=samplingBasicDenominatorBound V E :=
    Int.toNat_of_nonneg ((by norm_num : (0:ℤ)≤1).trans sampling_basic_denominator_bound_pos)
  have hMpos : 1≤M := by
    have H : (1:ℤ)≤(M:ℤ) := by rw [hM]; exact sampling_basic_denominator_bound_pos
    omega
  have HInput := (sampling_input_den_bit_bound q).1
  have hD : (0:ℤ)<(D:ℤ) := by exact_mod_cast HInput
  have hDq : (0:ℚ)<(D:ℚ) := by exact_mod_cast HInput
  obtain ⟨X,hX⟩ : ∃ X : E→ℤ,∀ e,q e=(X e:ℚ)/((D:ℤ):ℚ) := by
    choose X hX using sampling_input_is_grid q
    refine ⟨X,fun e=>?_⟩
    have H := (div_eq_iff hDq.ne').mpr (hX e).symm
    simpa using H.symm
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)
  obtain ⟨Atoms,CZ,hExec,hA,hCZ,hCBr,hTot,hLen,hMean⟩ :=
    sampling_exec_fractional_decompose_with_bits ed cols verts hCols hNodup hVerts q (D:ℤ) X hD hX hne hq
  let C := CZ.toNat
  have hCeq : (C:ℤ)=CZ := Int.toNat_of_nonneg hCZ.le
  have hC : 0<C := by omega
  have hCB : C≤M^(Fintype.card E) := by
    have HH : (C:ℤ)≤(M:ℤ)^(Fintype.card E) := by rwa [hCeq,hM]
    exact_mod_cast HH
  have hAGrid (a : (E→ℚ)×ℚ) (ha : a∈Atoms) : denominatorGrid (D*C) a.2 := by
    obtain ⟨_,_,p,_,_,hp⟩ := hA a ha
    have hPos : (0:ℤ)<(D:ℤ)*CZ := mul_pos hD hCZ
    have hPosQ : (0:ℚ)<(((D:ℤ)*CZ:ℤ):ℚ) := by exact_mod_cast hPos
    have H := ((div_eq_iff hPosQ.ne').mp hp.symm).symm
    refine ⟨p,?_⟩
    have HC : (((D:ℤ)*CZ:ℤ):ℚ)=((D*C:ℕ):ℚ) := by rw [← hCeq]; push_cast; rfl
    simpa only [HC] using H
  let P := (E→ℚ)×ℚ
  let T := P×List (SamplingAtom E)
  have HS (L : List P) (hL : ∀ a∈L,0<a.2 ∧ (fun e=>(a.1 e:ℝ))∈(fracSet ed).extremePoints ℝ) :
      ∃ (R : List T) (K : ℕ), R.map Prod.fst=L ∧
        samplingExecSpliceLists ed n L=some (R.map fun a=>(a.1.2,a.2)) ∧ 0<K ∧ K≤M^L.length ∧
        ∀ a∈R, SamplingListProbability ed a.2 ∧ a.2.length≤U ∧
          (∀ e,listSampleMarginal e a.2=rationalDiscount (ed e).card*a.1.1 e) ∧
          ∀ p∈a.2,denominatorGrid (G*K) p.1 := by
    induction L with
    | nil => exact ⟨[],1,rfl,rfl,by decide,by simp,by simp⟩
    | cons a L ih =>
      obtain ⟨R,K,hR,hExecR,hK,hKB,hRlaw⟩ := ih (fun a ha=>hL a (List.mem_cons_of_mem _ ha))
      obtain ⟨Z,R',hZR,hZ,hZB,hZlaw,hZLen,hZmarg,hZGrid⟩ :=
        sampling_exec_any_basic_correct n hn ed a.1 hE hr (hL a List.mem_cons_self).2
      have hZM : Z≤M := by
        have H : (Z:ℤ)≤(M:ℤ) := by rwa [hM]
        exact_mod_cast H
      refine ⟨(a,R')::R,Z*K,by simp [hR],?_,Nat.mul_pos hZ hK,?_,?_⟩
      · simp only [samplingExecSpliceLists,hZR,hExecR,List.map_cons]
      · rw [List.length_cons,pow_succ,mul_comm (M^L.length)]
        exact Nat.mul_le_mul hZM hKB
      · intro b hb
        rcases List.mem_cons.mp hb with HE|HE
        · subst b
          refine ⟨hZlaw,hZLen,hZmarg,fun p hp=>denominatorGrid_multiple ?_ (hZGrid p hp)⟩
          exact ⟨K,by change G*(Z*K)=G*Z*K; exact (Nat.mul_assoc G Z K).symm⟩
        · obtain ⟨hP,hSize,hMarg,hGrid⟩ := hRlaw b HE
          refine ⟨hP,hSize,hMarg,fun p hp=>denominatorGrid_multiple ?_ (hGrid p hp)⟩
          exact ⟨Z,by ring⟩
  obtain ⟨R,K,hR,hExecR,hK,hKB,hRlaw⟩ := HS Atoms (fun a ha=>⟨(hA a ha).1,(hA a ha).2.1⟩)
  let Ls := R.map (fun a=>(a.1.2,a.2))
  have hL (a : T) (ha : a∈R) : a.1∈Atoms := hR ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
  have hLL : Atoms.length=Ls.length := by rw [← hR]; simp [Ls]
  have hListTot : (Ls.map Prod.fst).sum=1 := by
    rw [← hR] at hTot
    simpa [Ls,List.map_map,Function.comp_def] using hTot
  have hSplice : SamplingListProbability ed (samplingSpliceLists Ls) := by
    apply sampling_splice_probability ed Ls _ hListTot
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨(hA b.1 (hL b hb)).1.le,(hRlaw b hb).1⟩
  refine ⟨Atoms,Ls,C,K,hExec,hExecR,hLen,hLL,hC,hCB,hK,
    hKB.trans (Nat.pow_le_pow_right hMpos hLen),hSplice,?_,?_,?_⟩
  · apply (sampling_splice_length Ls U ?_).trans
    · exact Nat.mul_le_mul_right U (hLL ▸ hLen)
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (hRlaw b hb).2.1
  · intro e
    change LeanSuite.SamplingThinning.marginal e (samplingSpliceLists Ls)=_
    rw [sampling_splice_marginal]
    have HE : ∀ a∈R, a.1.2*listSampleMarginal e a.2 =
        rationalDiscount (ed e).card*(a.1.2*a.1.1 e) := by
      intro a ha
      rw [(hRlaw a ha).2.2.1 e]
      ring
    have HL : (R.map (fun a=>a.1.2*listSampleMarginal e a.2))=
        R.map (fun a=>rationalDiscount (ed e).card*(a.1.2*a.1.1 e)) := List.map_congr_left HE
    change (Ls.map fun a=>a.1*listSampleMarginal e a.2).sum=_
    unfold Ls
    rw [List.map_map]
    change (R.map (fun a=>a.1.2*listSampleMarginal e a.2)).sum=_
    rw [HL,List.sum_map_mul_left]
    congr 1
    rw [← hMean e,← hR]
    simp only [samplingRationalAtomMean,List.map_map,Function.comp_def]
    congr 1
  · apply sampling_splice_grid Ls (D*C) (G*K)
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨hAGrid b.1 (hL b hb),(hRlaw b hb).2.2.2⟩

#print axioms sampling_exec_arbitrary_big_correct
end FKS
