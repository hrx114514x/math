import Suite.MatroidV22SparseLiteralPressureLocal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Exact outward price pressure. The first ordinary incidence spends
the actual uncovered load; only repeated incidences consume rho. -/
theorem sparse_literal_outer_price_pressure
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P K : Finset E) (hP : ∀ c,r c P=P.card) (x q : E→ℝ)
    (hx : ∀ e,0≤x e) :
    rankLoad (sparsePricePressure part ordinary x (fun f a => q a<q f ∧ a∉K)) (P∩K)≤
      rankLoad x (sparseLiteralClosure r P\K)+sparseLiteralOverlap r P x := by
  classical
  let U := sparseLiteralClosure r P
  let W := (P∩K).product (Finset.univ : Finset C)
  let hit (i : E×C) (a : E) := a∈sparseOrdinaryFiber part ordinary i.2 i.1 ∧ q a<q i.1 ∧ a∉K
  let deg (a : E) := (sparseBlockedColors r P a).card
  let cnt (a : E) := (W.filter (fun i => hit i a)).card
  have hCnt (a : E) : cnt a≤deg a := by
    have hh := sparse_true_ordinary_multiplicity r hr part loc hR h0 ordinary hOrd P hP W
      (fun i hi => (Finset.mem_inter.mp (Finset.mem_product.mp hi).1).1)
      hit a (fun i hi hh => hh.1)
    convert hh using 2
    ext i
    simp only [Finset.mem_filter]
  have hNZ (a : E) (ha : 0<cnt a) : a∈U\K := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ha
    have h := Finset.mem_filter.mp hi
    have hP' := (Finset.mem_inter.mp (Finset.mem_product.mp h.1).1).1
    have hb := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ordinary hOrd P i.2 i.1 hP' a h.2.1
    exact Finset.mem_sdiff.mpr ⟨(sparse_blocked_nonempty_iff r P a).mp ⟨i.2,hb⟩,h.2.2.2⟩
  have hSum : rankLoad (sparsePricePressure part ordinary x (fun f a => q a<q f ∧ a∉K)) (P∩K)=
      ∑ a : E,(cnt a:ℝ)*x a := by
    let af (i : E×C) := rankLoad x (@Finset.filter E (fun a => q a<q i.1 ∧ a∉K)
      (fun a => Classical.propDecidable (q a<q i.1 ∧ a∉K)) (sparseOrdinaryFiber part ordinary i.2 i.1))
    have hh := sparse_real_client_incidence_sum W hit x
    calc
      _ = ∑ i∈W,af i := by
        change (∑ f∈P∩K,∑ c : C,af (f,c))=_
        exact (Finset.sum_product (P∩K) (Finset.univ : Finset C) af).symm
      _ = ∑ i∈W,rankLoad x (Finset.univ.filter (hit i)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg (rankLoad x)
        ext a
        simp [hit]
      _ = _ := by
        refine (Eq.trans ?_ hh).trans (Finset.sum_congr rfl (fun a _ => ?_))
        · apply Finset.sum_congr rfl
          intro i _
          apply congrArg (rankLoad x)
          ext a
          simp only [Finset.mem_filter]
        · apply congrArg (fun n : ℕ => (n:ℝ)*x a)
          apply congrArg Finset.card
          ext i
          simp only [Finset.mem_filter]
  rw [hSum]
  have hFilt : (∑ a : E,(cnt a:ℝ)*x a)=∑ a∈U\K,(cnt a:ℝ)*x a := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ hn
    have hZero : cnt a=0 := by
      have hh : ¬0<cnt a := fun h => hn (hNZ a h)
      omega
    rw [hZero,Nat.cast_zero,zero_mul]
  rw [hFilt]
  calc
    _ ≤ ∑ a∈U\K,(x a+((deg a-1:ℕ):ℝ)*x a) := by
      apply Finset.sum_le_sum
      intro a ha
      have hPos : 1≤deg a := Finset.card_pos.mpr
        ((sparse_blocked_nonempty_iff r P a).mpr (Finset.mem_sdiff.mp ha).1)
      have hh := mul_le_mul_of_nonneg_right (show (cnt a:ℝ)≤deg a by exact_mod_cast hCnt a) (hx a)
      rw [Nat.cast_sub hPos,Nat.cast_one]
      nlinarith only [hh]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset : U\K⊆U) (fun e _ _ => mul_nonneg (by positivity) (hx e))) _

#print axioms sparse_literal_outer_price_pressure
end
end MatroidBounds
