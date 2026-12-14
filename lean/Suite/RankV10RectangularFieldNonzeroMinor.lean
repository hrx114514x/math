import Suite.RankV10ActualGramCommonShift
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
theorem injective_rectangular_field_matrix_has_nonzero_maximal_minor
    {K n m : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix m n K)
    (hA : Function.Injective A.mulVec) :
    ∃ j : n ↪ m, (A.submatrix j id).det≠0 := by
  classical
  let W := Set.range (fun i : m => A i)
  have hAtr : Module.finrank K (LinearMap.range Aᵀ.mulVecLin)=Fintype.card n := by
    have hh := (LinearEquiv.ofInjective A.mulVecLin hA).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at hh
    change Aᵀ.rank=Fintype.card n
    rw [Matrix.rank_transpose]
    exact hh.symm
  have hTR : LinearMap.range Aᵀ.mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hAtr,Module.finrank_fintype_fun_eq_card]
  have hLin : Aᵀ.mulVecLin=Fintype.linearCombination K (fun i : m => A i) := by
    apply LinearMap.ext
    intro x
    funext k
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hW : Submodule.span K W=⊤ := by
    rw [hLin,Fintype.range_linearCombination] at hTR
    exact hTR
  have empty : LinearIndepOn K id (∅ : Set (n→K)) := linearIndepOn_empty K id
  have sub : (∅ : Set (n→K))⊆W := Set.empty_subset _
  let R := empty.extend sub
  have hRW : R ⊆ W := empty.extend_subset sub
  have hSpan : Submodule.span K R=⊤ := by rw [empty.span_extend_eq_span sub,hW]
  have hRfin : R.Finite := (Set.finite_range _).subset hRW
  letI : Fintype R := hRfin.fintype
  let br : Basis R K (n→K) := Basis.mk (empty.linearIndepOn_extend sub)
    (by change ⊤ ≤ Submodule.span K (Set.range ((↑) : R → (n→K))); rw [Subtype.range_coe,hSpan])
  have card : Fintype.card n=Fintype.card R := by
    rw [←Module.finrank_eq_card_basis br,Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq card
  have pick (r : R) : ∃ i : m, A i=(r:n→K) := hRW r.2
  choose j hj using pick
  have hinj : Function.Injective j := by
    intro u v h
    apply Subtype.ext
    rw [←hj u,←hj v,h]
  let jE : n ↪ m := ⟨fun i => j (e i),hinj.comp e.injective⟩
  let S := A.submatrix jE id
  have hSi : Function.Injective S.mulVec := by
    intro u v he
    apply hA
    funext i
    let f : (n→K) →ₗ[K] K := {
      toFun := fun row => row ⬝ᵥ (u-v)
      map_add' := by intro x y; exact add_dotProduct x y (u-v)
      map_smul' := by intro c x; exact smul_dotProduct c x (u-v) }
    have hb (r : R) : f (br r)=0 := by
      have H := congrFun he (e.symm r)
      let i := e.symm r
      change ((∑ k, A (j (e i)) k*u k))=(∑ k, A (j (e i)) k*v k) at H
      have hbr : br r=(r:n→K) := Basis.mk_apply _ _ _
      rw [hbr]
      change ((r:n→K) ⬝ᵥ (u-v))=0
      rw [←hj r,dotProduct_sub,sub_eq_zero]
      have hi : e i=r := e.apply_symm_apply r
      simpa only [hi,dotProduct] using H
    have hz : f=0 := br.ext (fun r => hb r)
    have hi : f (A i)=0 := DFunLike.congr_fun hz (A i)
    change (A i ⬝ᵥ (u-v))=0 at hi
    rw [dotProduct_sub,sub_eq_zero] at hi
    exact hi
  exact ⟨jE,((Matrix.isUnit_iff_isUnit_det S).mp (Matrix.mulVec_injective_iff_isUnit.mp hSi)).ne_zero⟩


#print axioms injective_rectangular_field_matrix_has_nonzero_maximal_minor
end PPTRank
