import Suite.PrattResumeLabelCenteredInteriorGeometry
import Suite.PrattResumeLabelCenteredInteriorReindex
import Suite.PrattResumeLabelCenteredTriangularModel
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelInteriorNatCut (X : ℕ) : ℕ :=
  ⌊(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ)))⌋₊

theorem pratt_label_interior_natcut_le (X : ℕ) : prattLabelInteriorNatCut X≤X := by
  let Z := (X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ)))
  have hZ : 0≤Z := by unfold Z; positivity
  have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg (Real.log (X:ℝ))))
  have h₁ : (⌊Z⌋₊:ℝ)≤Z := Nat.floor_le hZ
  have h₂ : Z≤(X:ℝ) := (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)).trans_eq (mul_one _)
  change ⌊Z⌋₊≤X
  exact_mod_cast h₁.trans h₂

theorem pratt_label_interior_model_exact (X : ℕ) (Y : ℕ→ℝ) :
    (∑ d∈prattLabelSourceCutoff X,
      prattLabelInteriorSquareWeight X Y d/(d.totient:ℝ))=
      prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)+
      prattLabelTriangularOffDiag Y (prattLabelInteriorNatCut X) := by
  let U := Real.log (X:ℝ)
  let D := prattLabelSourceCutoff X
  let N := prattLabelInteriorNatCut X
  let P := prattLabelInteriorBasePrimes X
  let Q := (Finset.Icc 1 N).filter Nat.Prime
  let R := prattLabelInteriorInner X
  let F (d : ℕ) := 1/(d.totient:ℝ)
  have hN : N≤2*X := (pratt_label_interior_natcut_le X).trans (by omega)
  have hQ : Q⊆P := by
    intro q hq
    obtain ⟨H,hqp⟩:=Finset.mem_filter.mp hq
    obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp H
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂.trans hN⟩,hqp⟩
  have hPS : P.filter (fun q=>q∈D)=Q := by
    ext q
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩
    · intro h
      exact Finset.mem_filter.mpr ⟨hQ h,(Finset.mem_filter.mp h).1⟩
  have hR (q : ℕ) (hq : q∈P) :
      R q=((Finset.Icc 1 (N/q)).filter Nat.Prime).erase q := by
    have hq₀ := (Finset.mem_filter.mp hq).2.pos
    ext r
    constructor
    · intro hr
      obtain ⟨hr,hne,hM⟩:=Finset.mem_filter.mp hr
      obtain ⟨H,hp⟩:=Finset.mem_filter.mp hr
      have hrLe : r≤N/q := (Nat.le_div_iff_mul_le hq₀).mpr (by
        rw [Nat.mul_comm]; exact (Finset.mem_Icc.mp hM).2)
      exact Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp H).1,hrLe⟩,hp⟩⟩
    · intro hr
      obtain ⟨hne,hr⟩:=Finset.mem_erase.mp hr
      obtain ⟨hr,hrP⟩:=Finset.mem_filter.mp hr
      obtain ⟨hr₀,hrU⟩:=Finset.mem_Icc.mp hr
      have hM : q*r≤N := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hq₀).mp hrU
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr₀,hrU.trans ((Nat.div_le_self _ _).trans hN)⟩,hrP⟩,
        hne.symm,Finset.mem_Icc.mpr ⟨Nat.mul_pos hq₀ hr₀,hM⟩⟩
  have hRe := pratt_label_interior_square_weight_reindex X Y F
  have hSplit := pratt_label_interior_pairs_split X (fun z=>Y z.1*Y z.2*F (prattLabelPairDivisor z.1 z.2))
  dsimp only at hRe hSplit
  change (∑ d∈D,prattLabelInteriorSquareWeight X Y d*F d)=
    ∑ z∈((P×ˢP).filter (fun z=>prattLabelPairDivisor z.1 z.2∈D)),Y z.1*Y z.2*F (prattLabelPairDivisor z.1 z.2) at hRe
  rw [hSplit] at hRe
  rw [show (∑ d∈D,prattLabelInteriorSquareWeight X Y d/(d.totient:ℝ)) =
    (∑ d∈D,prattLabelInteriorSquareWeight X Y d*F d) from
    Finset.sum_congr rfl (fun d hd=>div_eq_mul_one_div _ _)]
  rw [hRe]
  rw [hPS]
  congr 1
  · unfold prattLabelPrimeChildModel
    apply Finset.sum_congr rfl
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).2
    rw [prattLabelPairDivisor,if_pos rfl,←pow_two]
    unfold F
    rw [Nat.totient_prime hqP,Nat.cast_sub hqP.one_lt.le,Nat.cast_one]
    exact (div_eq_mul_one_div _ _).symm
  · unfold prattLabelTriangularOffDiag
    symm
    calc
      _ = ∑ q∈Q,∑ r∈R q,Y q*Y r*F (prattLabelPairDivisor q r) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hR q (hQ hq),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := Finset.mem_erase.mp hr
        have hrP := (Finset.mem_filter.mp hr'.2).2
        have hqP := (Finset.mem_filter.mp hq).2
        rw [prattLabelPairDivisor,if_neg hr'.1.symm]
        unfold F
        rw [pratt_label_interior_totient q r hqP hrP hr'.1.symm,one_div,mul_inv]
        ring
      _ = _ := by
        apply Finset.sum_subset hQ
        intro q hq hq'
        have hEmpty : R q=∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨r,hr⟩
          obtain ⟨hr,hne,hM⟩:=Finset.mem_filter.mp hr
          have hr₀ := (Finset.mem_filter.mp hr).2.pos
          apply hq'
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
              (Nat.le_mul_of_pos_right q hr₀).trans (Finset.mem_Icc.mp hM).2⟩,
            (Finset.mem_filter.mp hq).2⟩
        rw [hEmpty,Finset.sum_empty]

#print axioms pratt_label_interior_model_exact
end
end Pratt
