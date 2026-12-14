import Suite.PPTActivationActualSupportProjection
import Suite.PPTActivationUniformSubsetGap
import Suite.PPTActivationPower
import Suite.PPTV24QuantSourceGrowthDimension

namespace PPTActivationFiniteGame
open PPTActivationEffects PPTActivationProjectionGap PPTActivationPower
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section

theorem actual_wordProduct_ofFn {S : Type*} [Monoid S] (n : ℕ) (Q : Fin n→S) :
    wordProduct n Q=(List.ofFn Q).prod := by
  induction n with
  | zero=>simp [wordProduct]
  | succ n ih=>rw [wordProduct,List.ofFn_succ,List.prod_cons,ih]

theorem actual_spectral_projection_word_gap {B X O : Type} [Fintype B] [DecidableEq B]
    (P : X→O→Matrix B B ℂ) (hP : ∀ x o,OrthogonalProjection (P x o))
    (steer : ∀ f : X→O,∀ v : B→ℂ,(∀ x,P x (f x)*ᵥv=v)→v=0)
    (r : ℕ) (target : Fin r→X) (surj : Function.Surjective target) (a : Fin r→O) :
    ‖wordProduct r (fun j=>P (target j) (a j))‖<1 := by
  classical
  let φ := Matrix.toEuclideanCLM (n:=B) (𝕜:=ℂ)
  let L (j : Fin r) := φ (P (target j) (a j))
  have φproj (j : Fin r) : IsProjection (L j) := by
    refine ⟨?_,?_⟩
    · change star (φ (P (target j) (a j)))=φ (P (target j) (a j))
      rw [←map_star]
      exact congrArg φ (hP (target j) (a j)).1.eq
    · dsimp only [L]
      rw [←map_mul,(hP (target j) (a j)).2]
  obtain ⟨pick,hpick⟩:=surj.hasRightInverse
  have triv (z : EuclideanSpace ℂ B) : (∀ Q∈List.ofFn L,Q z=z)→z=0 := by
    intro F
    let v : B→ℂ := (WithLp.equiv _ _) z
    have zz : z=(WithLp.equiv _ _).symm v := by simp [v]
    have vv (x : X) : P x (a (pick x))*ᵥv=v := by
      have K := F (L (pick x)) (List.mem_ofFn.mpr ⟨pick x,rfl⟩)
      rw [zz] at K
      unfold L at K
      rw [hpick x] at K
      dsimp only [φ] at K
      rw [Matrix.toEuclideanCLM_piLp_equiv_symm] at K
      exact (WithLp.equiv _ _).symm.injective K
    have v0 := steer (fun x=>a (pick x)) v vv
    apply (WithLp.equiv _ _).injective
    exact v0
  have gap := word_norm_lt_one (List.ofFn L)
    (fun Q hQ=>by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hQ; exact φproj j) triv
  rw [←actual_wordProduct_ofFn r L] at gap
  have E (n : ℕ) (Z : Fin n→Matrix B B ℂ) :
      φ (wordProduct n Z)=wordProduct n (fun j=>φ (Z j)) := by
    induction n with
    | zero=>simp [wordProduct]
    | succ n ih=>simp only [wordProduct,map_mul,ih]
  rw [Matrix.cstar_norm_def]
  change ‖φ (wordProduct r (fun j=>P (target j) (a j)))‖<1
  rw [E]
  exact gap

/-- A uniform bound for every complete answer table even when columns
correlate. Padding the question word to a power of two preserves the
actual fixed-space obstruction. -/
theorem actual_surjective_power_two_uniform_projection_gap
    {B X O : Type} [Fintype B] [DecidableEq B] [Fintype X] [Nonempty X] [Fintype O]
    (P : X→O→Matrix B B ℂ) (hP : ∀ x o,OrthogonalProjection (P x o))
    (steer : ∀ f : X→O,∀ v : B→ℂ,(∀ x,P x (f x)*ᵥv=v)→v=0) :
    ∃ r : ℕ,∃ target : Fin (2^r)→X,Function.Surjective target ∧
      ∃ γ : ℝ,0≤γ ∧ γ<1 ∧
        ∀ a : Fin (2^r)→O,‖wordProduct (2^r) (fun j=>P (target j) (a j))‖≤γ := by
  classical
  let r := Fintype.card X
  let e := Fintype.equivFin X
  let target (i : Fin (2^r)) : X :=
    if h : i.val<r then e.symm ⟨i.val,h⟩ else Classical.choice ‹Nonempty X›
  have surj : Function.Surjective target := by
    intro x
    have K : (e x).val<2^r := (e x).isLt.trans_le (LeanSuite.PPTSlot.quant_growth_nat_le_pow_two r)
    have D : (e x).val<r := (e x).isLt
    refine ⟨⟨(e x).val,K⟩,?_⟩
    unfold target
    exact (dif_pos D).trans (e.symm_apply_apply x)
  let size (a : Fin (2^r)→O) := ‖wordProduct (2^r) (fun j=>P (target j) (a j))‖
  let S := insert (0:ℝ) (Finset.univ.image size)
  have s0 : (0:ℝ)∈S := Finset.mem_insert_self _ _
  let γ := S.max' ⟨0,s0⟩
  refine ⟨r,target,surj,γ,Finset.le_max' S 0 s0,?_,?_⟩
  · have hm := Finset.max'_mem S ⟨0,s0⟩
    rcases Finset.mem_insert.mp hm with eq|hit
    · change γ=0 at eq
      rw [eq]
      norm_num
    · obtain ⟨a,_,eq⟩:=Finset.mem_image.mp hit
      change size a=γ at eq
      rw [←eq]
      exact actual_spectral_projection_word_gap P hP steer _ target surj a
  · intro a
    have A : size a∈S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
    exact Finset.le_max' S _ A

#print axioms actual_surjective_power_two_uniform_projection_gap
end
end PPTActivationFiniteGame
