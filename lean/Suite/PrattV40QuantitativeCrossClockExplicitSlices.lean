import Mathlib.Tactic

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

/-- Upper payroll for bad crossed pairs, by the actual group tags
and both clock times. Both orders are kept, with no extra factor. -/
theorem source_cross_clock_slice_ledger {A I : Type*}
    (R : Finset A) (G : Finset I) (W : Finset ℕ)
    (tag : A → I) (ht : ∀ p ∈ R,tag p ∈ G)
    (Sg : I → Finset A) (hSg : ∀ a ∈ G,∀ p,p ∈ Sg a ↔ p ∈ R ∧ tag p = a)
    (B : A → A → Prop) (d : (A×ℕ) → (A×ℕ) → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ a ∈ G,∀ b ∈ G,∀ j ∈ W,∀ l ∈ W,
      (∑ e ∈ (((Sg a).product (Sg b)).filter
        (fun e => B e.1 e.2)),d (e.1,j) (e.2,l)) ≤ C) :
    let F := R.product W
    (∑ i ∈ F,∑ j ∈ F,if B i.1 j.1 then d i j else 0) ≤
      (G.card:ℝ)^2*(W.card:ℝ)^2*C := by
  intro F
  let S := (F.product F).filter (fun e => B e.1.1 e.2.1)
  let D := (G.product G).product (W.product W)
  let key (e : (A×ℕ)×(A×ℕ)) : (I×I)×(ℕ×ℕ) :=
    ((tag e.1.1,tag e.2.1),(e.1.2,e.2.2))
  let f (e : (A×ℕ)×(A×ℕ)) := d e.1 e.2
  have hMap (e) (he : e ∈ S) : key e ∈ D := by
    obtain ⟨hF,_⟩ := Finset.mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hF
    obtain ⟨hp,hj⟩ := Finset.mem_product.mp h₁
    obtain ⟨hq,hl⟩ := Finset.mem_product.mp h₂
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht _ hp,ht _ hq⟩,Finset.mem_product.mpr ⟨hj,hl⟩⟩
  have hfiber (u : (I×I)×(ℕ×ℕ)) (hu : u ∈ D) :
      (∑ e ∈ S.filter (fun e => key e = u),f e) ≤ C := by
    obtain ⟨⟨a,b⟩,⟨j,l⟩⟩ := u
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_product.mp hu).1
    have hS : S.filter (fun e => key e = ((a,b),(j,l))) =
        (((Sg a).product (Sg b)).filter
          (fun e => B e.1 e.2)).image (fun e => ((e.1,j),(e.2,l))) := by
      ext e
      rcases e with ⟨⟨p,i⟩,⟨q,k⟩⟩
      constructor
      · intro he
        obtain ⟨hS,hK⟩ := Finset.mem_filter.mp he
        obtain ⟨hF,hB⟩ := Finset.mem_filter.mp hS
        obtain ⟨hFi,hFj⟩ := Finset.mem_product.mp hF
        have hp := (Finset.mem_product.mp hFi).1
        have hq := (Finset.mem_product.mp hFj).1
        change ((tag p,tag q),(i,k)) = ((a,b),(j,l)) at hK
        have hpa : tag p = a := congrArg (fun z : (I×I)×(ℕ×ℕ) => z.1.1) hK
        have hqb : tag q = b := congrArg (fun z : (I×I)×(ℕ×ℕ) => z.1.2) hK
        have hik : (i,k) = (j,l) := congrArg (fun z : (I×I)×(ℕ×ℕ) => z.2) hK
        exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(hSg a ha p).mpr ⟨hp,hpa⟩,
            (hSg b hb q).mpr ⟨hq,hqb⟩⟩,hB⟩,
          Prod.ext (Prod.ext rfl (congrArg Prod.fst hik).symm)
            (Prod.ext rfl (congrArg Prod.snd hik).symm)⟩
      · intro he
        obtain ⟨p',hP,hEq⟩ := Finset.mem_image.mp he
        obtain ⟨hF,hB⟩ := Finset.mem_filter.mp hP
        obtain ⟨hpa,hqb⟩ := Finset.mem_product.mp hF
        obtain ⟨hp,hpa'⟩ := (hSg a ha p'.1).mp hpa
        obtain ⟨hq,hqb'⟩ := (hSg b hb p'.2).mp hqb
        obtain ⟨hj,hl⟩ := Finset.mem_product.mp (Finset.mem_product.mp hu).2
        rw [← hEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp,hj⟩,
            Finset.mem_product.mpr ⟨hq,hl⟩⟩,hB⟩,by simp only [key,hpa',hqb']⟩
    rw [hS,Finset.sum_image]
    · obtain ⟨hg,hw⟩ := Finset.mem_product.mp hu
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hg
      obtain ⟨hj,hl⟩ := Finset.mem_product.mp hw
      exact hB a ha b hb j hj l hl
    · intro e he e' he' h
      exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
  have he : (∑ i ∈ F,∑ j ∈ F,if B i.1 j.1 then d i j else 0) = ∑ e ∈ S,f e := by
    unfold S f
    rw [Finset.sum_filter]
    exact (Finset.sum_product' F F (fun i j => if B i.1 j.1 then d i j else 0)).symm
  rw [he,← Finset.sum_fiberwise_of_maps_to hMap]
  refine (Finset.sum_le_sum hfiber).trans_eq ?_
  have hD : D.card = (G.card*G.card)*(W.card*W.card) :=
    (Finset.card_product _ _).trans (congrArg₂ (·*·) (Finset.card_product G G) (Finset.card_product W W))
  rw [Finset.sum_const,nsmul_eq_mul,hD]
  push_cast
  ring

#print axioms source_cross_clock_slice_ledger
end
end QuantitativePratt
