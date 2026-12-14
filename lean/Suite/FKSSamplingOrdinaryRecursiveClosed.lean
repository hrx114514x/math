import Suite.FKSSamplingReducedOrdinaryClosed
import Suite.FKSSamplingRepeatedReduction
import Suite.FKSGroupGainBasicRational

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
noncomputable section

theorem ordinary_reduced_sampling_solver_closed (n : ℕ) (hn : 2≤n) :
    ReducedSamplingSolver n := by
  classical
  intro V E dv de fv fe ed x hN hr hx hp hGap
  by_cases hE : Nonempty E
  · let e₀ := hE.some
    have hne (e : E) : (ed e).Nonempty :=
      Finset.card_pos.mp ((by decide : 0<2).trans_le (hr e).1)
    let v₀ := (hne e₀).choose
    have hi : Function.Injective ed := positive_basic_no_parallel ed x hx hp
    obtain ⟨q,hq⟩ := gain_positive_basic_rational ed x hx hp
    let y (e : E) : ℚ := (1/((ed e).card-1+1/((ed e).card:ℚ)))*q e
    have hY (e : E) : (y e:ℝ)=edgeMass ed x e := by
      simp [y,edgeMass,discount,rankFactor,hq,Rat.cast_div,Rat.cast_add,Rat.cast_sub,
        Rat.cast_mul,Rat.cast_one,Rat.cast_natCast]
    have hB (e : E) : 0≤y e ∧ y e≤1 := by
      have hRa : 1≤(ed e).card := (hne e).card_pos
      have hD : 0≤discount (ed e).card := sampling_discount_nonneg hRa
      have hD1 : discount (ed e).card≤1 :=
        (sampling_discount_le (by decide : 1≤1) hRa).trans (by norm_num [discount,rankFactor])
      have hX1 : x e≤1 := by
        obtain ⟨v,hve⟩ := hne e
        exact (Finset.single_le_sum (fun f _=>hx.1.1 f)
          (show e∈vertexRow ed v from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hve⟩)).trans (hx.1.2 v)
      have h0 : 0≤edgeMass ed x e := mul_nonneg hD (hx.1.1 e)
      have h1 : edgeMass ed x e≤1 := by
        have H := mul_le_mul hD1 hX1 (hx.1.1 e) (by norm_num : (0:ℝ)≤1)
        simpa only [one_mul] using H
      have hA : 0≤(y e:ℝ) := by rw [hY]; exact h0
      have hB : (y e:ℝ)≤1 := by rw [hY]; exact h1
      exact ⟨by exact_mod_cast hA,by exact_mod_cast hB⟩
    obtain ⟨_,_,_,H⟩ := ordinary_sampling_reduced_exact (V:=V) (E:=E)
    obtain ⟨_,I,fi,m,w,_,_,hm,hw,hT,hMarg⟩ := H ed x y n hn e₀ v₀ hN
      hx hp hi (fun e=>(hr e).1) hx.1 hY hB hGap
    letI := fi
    let P := pushWeights m (fun i=>(w i:ℝ))
    refine ⟨P,pushWeights_law ed m _ (fun i=>by exact_mod_cast (hw i).le)
      (by exact_mod_cast hT) (fun i _=>hm i),?_⟩
    intro e
    rw [pushWeights_marginal,← hY]
    calc
      _ = ((∑ i,if e∈m i then w i else 0 : ℚ):ℝ) := by
        change _ = Rat.castHom ℝ _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : e∈m i <;> simp [hi]
      _ = _ := congrArg (fun u : ℚ=>(u:ℝ)) (hMarg e)
  · let P (m : Finset E) : ℝ := if m=∅ then 1 else 0
    refine ⟨P,⟨fun m=>by unfold P; split <;> norm_num,by simp [P],?_⟩,?_⟩
    · intro m hm
      have H : m=∅ := by ext e; exact (hE ⟨e⟩).elim
      simp [H,Matching]
    · intro e
      exact (hE ⟨e⟩).elim

/-- Removes the last assumed solver from the true ordinary
sampling/reduction theorem on a positive basic support. -/
theorem ordinary_positive_basic_sampling_closed (n : ℕ) (hn : 2≤n)
    {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (ed : E→Finset V) (x : E→ℝ) (hN : Fintype.card E≤n)
    (hr : ∀ e,2≤(ed e).card ∧ (ed e).card≤n)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hp : ∀ e,0<x e) :
    ∃ p,Law ed p ∧ ∀ e,marginal p e=edgeMass ed x e :=
  exact_basic_sampling_from_reduced_gap n hn (ordinary_reduced_sampling_solver_closed n hn)
    (Fintype.card E) V E rfl ed x hN hr hx hp

#print axioms ordinary_reduced_sampling_solver_closed
#print axioms ordinary_positive_basic_sampling_closed
end
end FKS
