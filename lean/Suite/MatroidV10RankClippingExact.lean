import Suite.MatroidV10CriticalRankSet
import Suite.MatroidTightChainExist
import Suite.MatroidV10RefinementRealized

namespace MatroidBounds
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

private theorem uniform_positive_slack (A : Finset (Finset E)) (f : Finset E → ℝ)
    (h : ∀ S∈A, 0<f S) : ∃ δ:ℝ, 0<δ ∧ ∀ S∈A, δ≤f S := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert S A hs ih =>
    obtain ⟨δ,hδ,hA⟩ := ih (fun T hT => h T (Finset.mem_insert_of_mem hT))
    refine ⟨min (f S) δ,lt_min (h S (Finset.mem_insert_self _ _)) hδ,?_⟩
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl|hm
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hA _ hm)

/-- The actual common pattern behind residual capacity clipping and
    fractional base extension. From a feasible lower vector below an
    upper vector, maximize coordinate sum. Every unsaturated coordinate
    lies in one genuine tight rank set. -/
theorem rank_box_max_tight_covers_unsaturated
    (r : Finset E → ℕ) (h0 : r ∅=0)
    (hSub : ∀ A B, r (A∪B)+r (A∩B)≤r A+r B)
    (a b : E → ℝ) (ha : ∀ e, 0≤a e) (hab : ∀ e,a e≤b e)
    (hFeas : ∀ A, rankLoad a A≤r A) :
    ∃ (x : E → ℝ) (T : Finset E), (∀ e, a e≤x e ∧ x e≤b e) ∧
      (∀ A, rankLoad x A≤r A) ∧ rankLoad x T=r T ∧
      (∀ e, e∉T → x e=b e) := by
  classical
  let cube : Set (E → ℝ) := Set.pi Set.univ (fun e => Set.Icc (a e) (b e))
  let rankRows : Set (E → ℝ) := ⋂ A : Finset E, {y | rankLoad y A≤(r A:ℝ)}
  let K := cube∩rankRows
  have hK : IsCompact K := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_iInter fun A => isClosed_le (continuous_finset_sum _ fun e _ => continuous_apply e) continuous_const)
  have hK0 : a∈K := ⟨fun e _ => ⟨le_rfl,hab e⟩,Set.mem_iInter.mpr hFeas⟩
  obtain ⟨x,hx,hMax⟩ := hK.exists_isMaxOn ⟨a,hK0⟩
    (continuous_finset_sum _ fun e _ => continuous_apply e).continuousOn
  have hBox (e : E) : a e≤x e ∧ x e≤b e := hx.1 e (Set.mem_univ e)
  have hR (A : Finset E) : rankLoad x A≤r A := Set.mem_iInter.mp hx.2 A
  obtain ⟨T,hT,hTop⟩ := top_tight_exists x r h0 hR hSub
  refine ⟨x,T,hBox,hR,hT,?_⟩
  intro e he
  apply le_antisymm (hBox e).2
  apply le_of_not_gt
  intro hlt
  let hit : Finset (Finset E) := Finset.univ.filter (fun A => e∈A)
  obtain ⟨δ,hδ,hSmall⟩ := uniform_positive_slack hit (fun A => (r A:ℝ)-rankLoad x A) (by
    intro A hA
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hR A)
    intro h
    exact he (hTop A h (Finset.mem_filter.mp hA).2))
  let s := min δ (b e-x e)
  have hs : 0<s := lt_min hδ (sub_pos.mpr hlt)
  let y (f : E) := x f+(if f=e then s else 0)
  have hSum (A : Finset E) : rankLoad y A=rankLoad x A+if e∈A then s else 0 := by
    simp only [rankLoad,y,Finset.sum_add_distrib,Finset.sum_ite_eq']
  have hy : y∈K := by
    refine ⟨?_,Set.mem_iInter.mpr ?_⟩
    · intro f _
      by_cases h : f=e
      · subst f
        have hh : s≤b e-x e := min_le_right δ (b e-x e)
        change a e≤y e ∧ y e≤b e
        have hval : y e=x e+s := by unfold y; rw [if_pos rfl]
        rw [hval]
        exact ⟨by linarith only [(hBox e).1,hs],by linarith only [hh]⟩
      · simpa only [y,if_neg h,add_zero] using hBox f
    · intro A
      change rankLoad y A≤_
      rw [hSum]
      by_cases h : e∈A
      · rw [if_pos h]
        have hh := (min_le_left δ (b e-x e)).trans (hSmall A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        linarith only [hh]
      · simpa [h] using hR A
  have hh := hMax hy
  change rankLoad y Finset.univ≤rankLoad x Finset.univ at hh
  rw [hSum,if_pos (Finset.mem_univ e)] at hh
  linarith only [hh,hs]

/-- Residual clipping attains the maximum rank-row violation as its exact
    mass loss. This is a constructive finite-polytope statement, not an
    assumed clipping oracle. -/
theorem downward_rank_clipping_exact_loss
    (r : Finset E → ℕ) (h0 : r ∅=0)
    (hSub : ∀ A B, r (A∪B)+r (A∩B)≤r A+r B)
    (x : E → ℝ) (hx : ∀ e, 0≤x e)
    (B : ℝ) (hB : ∀ A, rankLoad x A-(r A:ℝ)≤B) :
    ∃ z : E → ℝ, (∀ e, 0≤z e ∧ z e≤x e) ∧ (∀ A, rankLoad z A≤r A) ∧
      rankLoad x Finset.univ-rankLoad z Finset.univ≤B := by
  classical
  obtain ⟨z,T,hbox,hz,hT,hSat⟩ :=
    rank_box_max_tight_covers_unsaturated r h0 hSub (fun _ => 0) x (by simp) hx
      (fun A => by simp [rankLoad])
  refine ⟨z,hbox,hz,?_⟩
  have hE : rankLoad z (Finset.univ\T)=rankLoad x (Finset.univ\T) :=
    Finset.sum_congr rfl (fun e he => hSat e (Finset.mem_sdiff.mp he).2)
  have hU (w : E → ℝ) : rankLoad w (Finset.univ\T)+rankLoad w T=rankLoad w Finset.univ :=
    Finset.sum_sdiff (Finset.subset_univ T)
  linarith only [hU x,hU z,hE,hT,hB T]

/-- Actual coordinatewise extension to a fractional basis. -/
theorem extend_to_fractional_basis
    (r : Finset E → ℕ) (h0 : r ∅=0) (hCard : ∀ A,r A≤A.card)
    (hSub : ∀ A B, r (A∪B)+r (A∩B)≤r A+r B)
    (x : E → ℝ) (hx : ∀ e, 0≤x e) (hFeas : ∀ A, rankLoad x A≤r A) :
    ∃ w : E → ℝ, (∀ e, x e≤w e ∧ w e≤1) ∧ (∀ A, rankLoad w A≤r A) ∧
      rankLoad w Finset.univ=r Finset.univ := by
  classical
  have hC (e : E) : x e≤1 := by
    have hh := hFeas {e}
    have hR : (r {e}:ℝ)≤1 := by exact_mod_cast (show r {e}≤1 by simpa using hCard {e})
    exact (by simpa [rankLoad] using hh : x e≤r {e}).trans hR
  obtain ⟨w,T,hbox,hw,hT,hSat⟩ := rank_box_max_tight_covers_unsaturated r h0 hSub x
    (fun _ => 1) hx hC hFeas
  refine ⟨w,hbox,hw,le_antisymm (hw _) ?_⟩
  have hStep (A : Finset E) (e : E) : r (insert e A)≤r A+1 := by
    have hh := hSub A {e}
    have hR : r {e}≤1 := by simpa using hCard {e}
    have he : A∪{e}=insert e A := by ext f; simp [or_comm]
    rw [he] at hh
    omega
  have hRank := rank_le_rank_add_card_extra r hStep T (Finset.univ\T)
  rw [show T∪(Finset.univ\T)=Finset.univ by ext e; simp] at hRank
  have hW : rankLoad w (Finset.univ\T)=((Finset.univ\T).card:ℝ) := by
    calc
      rankLoad w (Finset.univ\T) = ∑ e ∈ Finset.univ\T,(1:ℝ) :=
        Finset.sum_congr rfl (fun e he => hSat e (Finset.mem_sdiff.mp he).2)
      _ = _ := by simp
  have hU : rankLoad w (Finset.univ\T)+rankLoad w T=rankLoad w Finset.univ :=
    Finset.sum_sdiff (Finset.subset_univ T)
  have hh : (r Finset.univ:ℝ)≤(r T:ℝ)+((Finset.univ\T).card:ℝ) := by exact_mod_cast hRank
  linarith only [hh,hU,hW,hT]

#print axioms rank_box_max_tight_covers_unsaturated
#print axioms downward_rank_clipping_exact_loss
#print axioms extend_to_fractional_basis
end
end MatroidBounds
