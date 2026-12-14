import Suite.MatroidV10PrivatePrefixRank
import Suite.MatroidV10PrivateDualRank
import Suite.MatroidV10RankClippingExact
import Suite.MatroidV10TwoMatroidIntersection
import Mathlib.Algebra.Order.Floor.Semiring

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {V I G : Type} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] [Fintype G] [DecidableEq G]

/-- Actual laminar rank law on private slots: each group has nested
    prefix constraints, and groups do not mix. No supplied deletion law. -/
theorem private_prefix_deletion_law
    (r : Finset V → ℕ) (h0 : r ∅=0) (hCard : ∀ A,r A≤A.card)
    (hMono : ∀ ⦃A B⦄, A⊆B → r A≤r B)
    (hSub : ∀ A B,r (A∪B)+r (A∩B)≤r A+r B)
    (owner : V → G) (pref : G → I → Finset V)
    (hEmpty : ∀ g, ∃ i, pref g i=∅)
    (hChain : ∀ g i j, pref g i⊆pref g j ∨ pref g j⊆pref g i)
    (p : V → ℝ) (hp : ∀ v,0≤p v) (hpFeas : ∀ A,rankLoad p A≤r A) :
    ∃ (q : V → ℝ) (μ : Finset V → ℝ),
      (∀ v,0≤q v ∧ q v≤1-p v) ∧
      (Critical.Law (fun D => r (Finset.univ\D)=(Finset.univ\D).card ∧
        ∀ g i, ((D.filter (fun v => owner v=g))∩pref g i).card ≤
          ⌈rankLoad q (pref g i)⌉₊) μ) ∧
      (∀ v,Critical.marginal μ v=q v) := by
  classical
  obtain ⟨p',hp',hFeas,hFull⟩ := extend_to_fractional_basis r h0 hCard hSub p hp hpFeas
  let q (v : V) := 1-p' v
  obtain ⟨hEq,hD0,hDC,hDM,hDS⟩ := finite_dual_rank_axioms r h0 hCard hMono hSub
  have hDQ := finite_dual_fractional_basis r p' h0 (fun v => (hp' v).2) hFeas hFull hEq
  let cap (g : G) (i : I) := ⌈rankLoad q (pref g i)⌉₊
  let row (g : G) := prefixQuotaRank (pref g) (cap g)
  let part (A : Finset V) (g : G) := A.filter (fun v => owner v=g)
  let R (A : Finset V) := ∑ g : G,row g (part A g)
  have hE (g : G) : ∃ i,pref g i=∅ ∧ cap g i=0 := by
    obtain ⟨i,hi⟩ := hEmpty g
    exact ⟨i,hi,by simp [cap,hi,rankLoad]⟩
  have hA (g : G) := prefix_quota_rank_axioms (pref g) (cap g) (hE g) (hChain g)
  have hSPart (A : Finset V) (f : V → ℝ) : (∑ g : G,rankLoad f (part A g))=rankLoad f A :=
    Finset.sum_fiberwise A owner f
  have hCPart (A : Finset V) : ∑ g : G,(part A g).card=A.card := by
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_fiberwise A owner (fun _ => (1:ℕ))
  have hR0 : R ∅=0 := by
    simp only [R,part,Finset.filter_empty]
    exact Finset.sum_eq_zero (fun g _ => (hA g).1)
  have hRC (A : Finset V) : R A≤A.card := by
    rw [← hCPart A]
    exact Finset.sum_le_sum (fun g _ => (hA g).2.1 _)
  have hRM (A B : Finset V) (hAB : A⊆B) : R A≤R B :=
    Finset.sum_le_sum (fun g _ => (hA g).2.2.1
      (fun v hv => Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩))
  have hRS (A B : Finset V) : R (A∪B)+R (A∩B)≤R A+R B := by
    have hu (g : G) : part (A∪B) g=part A g∪part B g := by ext e; simp only [part,Finset.mem_filter,Finset.mem_union]; tauto
    have hi (g : G) : part (A∩B) g=part A g∩part B g := by ext e; simp [part,and_assoc,and_left_comm]
    simp only [R,← Finset.sum_add_distrib,hu,hi]
    exact Finset.sum_le_sum (fun g _ => (hA g).2.2.2 _ _)
  have hQOne (e : V) : q e≤1 := by
    have h : 0≤p' e := (hp e).trans (hp' e).1
    exact sub_le_self _ h
  have hQPart (g : G) (A : Finset V) : rankLoad q A≤row g A := by
    obtain ⟨i,hi⟩ := prefix_rank_attained (pref g) (cap g) A
    change row g A=cap g i+(A\pref g i).card at hi
    rw [hi,Nat.cast_add]
    have hFrame : rankLoad q (A\pref g i)+rankLoad q (A∩pref g i)=rankLoad q A := by
      have hu : (A\pref g i)∪(A∩pref g i)=A := by
        ext e; by_cases h : e∈pref g i <;> simp [h]
      have hDis : Disjoint (A\pref g i) (A∩pref g i) :=
        Finset.disjoint_left.mpr (fun v hv hvi => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hvi).2)
      calc
        _ = rankLoad q ((A\pref g i)∪(A∩pref g i)) := (Finset.sum_union hDis).symm
        _ = _ := congrArg (rankLoad q) hu
    have hOne : rankLoad q (A\pref g i)≤((A\pref g i).card:ℝ) := by
      calc
        _ ≤ ∑ e ∈ A\pref g i,(1:ℝ) := Finset.sum_le_sum (fun e _ => hQOne e)
        _ = _ := by simp
    have hPref : rankLoad q (A∩pref g i)≤cap g i :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun e _ _ => hDQ.1 e)).trans
        (Nat.le_ceil _)
    linarith only [hFrame,hOne,hPref]
  have hQF (A : Finset V) : rankLoad q A≤R A := by
    rw [← hSPart A q,Nat.cast_sum]
    exact Finset.sum_le_sum (fun g _ => hQPart g (part A g))
  let ranks : Bool → Finset V → ℕ := fun c => if c then R else finiteDualRank r
  have hQ : q∈commonRankSet ranks := ⟨hDQ.1,by intro c A;cases c; exact hDQ.2.1 A; exact hQF A⟩
  obtain ⟨μ,hμ,hMarg⟩ := two_matroid_common_rank_law ranks
    (by intro c;cases c; exact hD0; exact hR0)
    (by intro c;cases c; exact hDC; exact hRC)
    (by intro c A B h;cases c; exact hDM h; exact hRM A B h)
    (by intro c A B;cases c; exact hDS A B; exact hRS A B) q hQ
  have hBase (D : Finset V) (hD : 0<μ D) : D.card=finiteDualRank r Finset.univ := by
    have hCap (F : Finset V) : μ F*(F.card:ℝ)≤μ F*(finiteDualRank r Finset.univ:ℝ) := by
      by_cases hf : 0<μ F
      · have ha : finiteDualRank r F=F.card := hμ.2.2 F hf false
        have h := hDM (Finset.subset_univ F)
        rw [ha] at h
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hμ.1 F)
      · have hz : μ F=0 := le_antisymm (le_of_not_gt hf) (hμ.1 F)
        simp [hz]
    have hSum : (∑ F : Finset V, μ F*(F.card:ℝ)) = rankLoad q Finset.univ := by
      have he (F : Finset V) : (F.card:ℝ)=∑ e : V, if e∈F then (1:ℝ) else 0 := by
        rw [← Finset.sum_filter,Finset.filter_univ_mem]
        simp
      simp_rw [he,Finset.mul_sum,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _ => hMarg e)
    by_cases hn : D.card=finiteDualRank r Finset.univ
    · exact hn
    · exfalso
      have hlt : (D.card:ℝ)<finiteDualRank r Finset.univ := by
        have h := hDM (Finset.subset_univ D)
        have ha : finiteDualRank r D=D.card := hμ.2.2 D hD false
        rw [ha] at h
        exact_mod_cast (lt_of_le_of_ne h hn)
      have hh := Finset.sum_lt_sum (fun F (_ : F∈Finset.univ) => hCap F)
        ⟨D,Finset.mem_univ _,mul_lt_mul_of_pos_left hlt hD⟩
      rw [hSum,hDQ.2.2,← Finset.sum_mul,hμ.2.1,one_mul] at hh
      exact lt_irrefl _ hh
  refine ⟨q,μ,(fun v => ⟨hDQ.1 v,sub_le_sub_left (hp' v).1 1⟩),⟨hμ.1,hμ.2.1,?_⟩,hMarg⟩
  intro D hD
  refine ⟨?_,?_⟩
  · have hC : finiteDualRank r D=D.card := hμ.2.2 D hD false
    have hED := hEq D
    have hEU := hEq Finset.univ
    have hBaseD := hBase D hD
    have hComp := Finset.card_sdiff (Finset.subset_univ D)
    simp only [Finset.card_univ,Finset.sdiff_self,h0,add_zero] at hEU hComp
    omega
  · have hR : R D=D.card := hμ.2.2 D hD true
    have hEach (g : G) : row g (part D g)=(part D g).card := by
      apply le_antisymm ((hA g).2.1 _) 
      apply le_of_not_gt
      intro hn
      have hh := Finset.sum_lt_sum (fun g (_ : g∈Finset.univ) => (hA g).2.1 (part D g))
        ⟨g,Finset.mem_univ _,hn⟩
      rw [hCPart D,← hR] at hh
      exact lt_irrefl _ hh
    exact fun g i => (quota_rank_independent_iff _ _ (hE g) (part D g)).mp (hEach g) i

#print axioms private_prefix_deletion_law
end
end MatroidBounds
