import Suite.MatroidV22SparseMixedExact
import Suite.MatroidV22SparseMixedZeroSupport

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq V] [Nonempty C] [Nonempty V]

/-- Full weighted Thm. 6: arbitrary original ranks, with loops and
zero-mass coordinates, either literal exceptional-count condition, and
both the standard and no-plane objective bounds. -/
theorem sparse_mixed_transversal_original_weighted
    (part : C→E→B) (r : C×B→Finset E→ℕ)
    (hr0 : ∀ i,r i ∅=0) (hrC : ∀ i S,r i S≤S.card)
    (hrM : ∀ i,∀ ⦃S T⦄,S⊆T → r i S≤r i T)
    (hrS : ∀ i S T,r i (S∪T)+r i (S∩T)≤r i S+r i T)
    (exceptional : C→B→Prop) (adj : C→B→E→V→Prop)
    (hMatch : ∀ c b,¬exceptional c b → ∀ S,(∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E→Option V,Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S,∃ v,a e=some v ∧ adj c b e v))
    (x q : E→ℝ) (hx : ∀ e,0≤x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hExc : (∃ A : Finset C,A.card≤Fintype.card C/1000 ∧
      ∀ c,c∉A → ∀ b,¬exceptional c b) ∨
      (∀ e,((Finset.univ : Finset C).filter (fun c => exceptional c (part c e))).card≤
        Fintype.card C/1000-1))
    (improve : Bool) (hNo : improve=true → ¬HasFiniteProjectivePlane d) :
    let β := (d:ℝ)-(if improve then 1/(1000*((d:ℝ)+1)) else 0)
    ∃ S : Finset E,(∀ c,sparseDirectRank part r c S=S.card) ∧
      (∑ e : E,q e*x e)≤β*rankLoad q S := by
  classical
  dsimp only
  let m := Fintype.card C/1000
  have hmp : 0<m := by dsimp [m]; rw [hK]; omega
  have hm : (m:ℝ)≤(Fintype.card C:ℝ)/1000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
    exact_mod_cast (Nat.div_mul_le_self (Fintype.card C) 1000)
  have hReservation : ∃ (ret : C→B→Prop) (c₀ : C), (∀ b,ret c₀ b) ∧
      (∀ c b,¬ret c b → ¬exceptional c b) ∧
      ∀ e,((Finset.univ : Finset C).filter (fun c => ret c (part c e))).card≤m := by
    rcases hExc with ⟨A,hA,hEA⟩|hExc
    · let c₀ : C := if h : A.Nonempty then h.choose else Classical.choice inferInstance
      let ret (c : C) (_ : B) := c∈insert c₀ A
      refine ⟨ret,c₀,fun _ => Finset.mem_insert_self _ _,fun c b hh => hEA c
        (fun h => hh (Finset.mem_insert_of_mem h)) b,?_⟩
      intro e
      have he : ((Finset.univ : Finset C).filter (fun c => ret c (part c e)))=insert c₀ A := by
        ext c
        simp [ret]
      have hI : (insert c₀ A).card≤m := by
        by_cases h : A.Nonempty
        · have hc : c₀∈A := by simpa only [c₀,dif_pos h] using h.choose_spec
          rwa [Finset.insert_eq_of_mem hc]
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]
          change ({c₀} : Finset C).card≤m
          simpa only [Finset.card_singleton] using hmp
      rw [← he] at hI
      convert hI using 2 <;> (ext c; simp only [Finset.mem_filter])
    · let c₀ : C := Classical.choice inferInstance
      let ret (c : C) (b : B) := c=c₀ ∨ exceptional c b
      refine ⟨ret,c₀,fun _ => Or.inl rfl,fun c b h hr => h (Or.inr hr),?_⟩
      intro e
      let A := (Finset.univ : Finset C).filter (fun c => exceptional c (part c e))
      have he : ((Finset.univ : Finset C).filter (fun c => ret c (part c e)))=insert c₀ A := by
        ext c
        simp [A,ret]
      have h1 := Finset.card_insert_le c₀ A
      have h2 : A.card≤m-1 := hExc e
      have hI : (insert c₀ A).card≤m := by omega
      rw [← he] at hI
      convert hI using 2 <;> (ext c; simp only [Finset.mem_filter])
  obtain ⟨ret,c₀,hRes,hEx,hCount⟩ := hReservation
  apply sparse_mixed_restore_zero_support part r hr0 hrC hrM hrS ret adj
    (fun c b h => hMatch c b (hEx c b h)) x q hx hFeas m hCount
  intro F hF hDF p R hR D hMatch' hCount' y price hy hFeas'
  letI : Fintype F := hF
  letI : DecidableEq F := hDF
  have hCount'' (f : F) : ((Finset.univ : Finset C).filter (fun c => ret c (p c f))).card≤m := by
    convert hCount' f using 2 <;> (ext c; simp only [Finset.mem_filter])
  cases improve
  · simp only [Bool.false_eq_true,if_false,sub_zero]
    apply sparse_mixed_transversal_exact_weighted p R hR ret c₀ hRes D hMatch' y price hy hFeas' d hd hK m hm
    intro f
    convert hCount'' f using 2 <;> (ext c; simp only [Finset.mem_filter])
  · simp only [ite_true]
    apply sparse_mixed_transversal_no_plane_weighted p R hR ret c₀ hRes D hMatch' y price hy hFeas' d hd hK
      (hNo rfl) m hm
    intro f
    convert hCount'' f using 2 <;> (ext c; simp only [Finset.mem_filter])

#print axioms sparse_mixed_transversal_original_weighted
end
end MatroidBounds
