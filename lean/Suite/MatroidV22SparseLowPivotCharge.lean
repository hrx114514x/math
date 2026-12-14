import Suite.MatroidV22SparseCapacityLedger

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseOrdinarySlack (part : C→E→B) (ordinary : C×B→Prop) (P : Finset E) (x : E→ℝ) : ℝ :=
  ∑ i ∈ sparseOrdinaryRows part ordinary P,(1-rankLoad x (sparseOrdinaryFiber part ordinary i.2 i.1))

private theorem sparse_ledger_scalar (C0 P M T H L : Prop)
    [Decidable C0] [Decidable P] [Decidable M] [Decidable T] [Decidable H] [Decidable L]
    (x z : ℝ) (hx : 0≤x) (hz : 0≤z) (hzx : z≤x)
    (hClass : C0 ∨ P ∨ M ∨ (L ∧ (T ∨ H))) :
    x≤(if C0 then x else 0)+(if P then x else 0)+(if M then x else 0)+
      (if T then z else 0)+(if H then z else 0)+(if L then x-z else 0) := by
  have c0 : 0≤(if C0 then x else 0) := by split <;> simp [hx]
  have p0 : 0≤(if P then x else 0) := by split <;> simp [hx]
  have m0 : 0≤(if M then x else 0) := by split <;> simp [hx]
  have t0 : 0≤(if T then z else 0) := by split <;> simp [hz]
  have h0 : 0≤(if H then z else 0) := by split <;> simp [hz]
  have l0 : 0≤(if L then x-z else 0) := by split <;> simp [hzx]
  rcases hClass with hC|hP|hM|⟨hL,hT|hH⟩
  · rw [if_pos hC]; linarith only [p0,m0,t0,h0,l0]
  · rw [if_pos hP]; linarith only [c0,m0,t0,h0,l0]
  · rw [if_pos hM]; linarith only [c0,p0,t0,h0,l0]
  · rw [if_pos hT,if_pos hL]; linarith only [c0,p0,m0,h0]
  · rw [if_pos hH,if_pos hL]; linarith only [c0,p0,m0,t0]

/-- The second deterministic capacity charge in Exact Sparse Eq. (6).
Every contribution is attached to its original pivot/summand row;
only private single blockers take a clipping loss. -/
theorem sparse_literal_low_pivot_charge
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P W T : Finset E) (hP : ∀ c,r c P=P.card) (hW : W⊆P)
    (x z q : E→ℝ) (hx : ∀ e,0≤x e) (hz : ∀ e,0≤z e ∧ z e≤x e)
    (hX : ∀ c T,rankLoad x T≤r c T)
    (k h : ℝ) (hk : 2≤k) (hK : (Fintype.card C:ℝ)=k)
    (hOrdN : ∀ f∈W,k-h≤((Finset.univ.filter (fun c => ordinary (c,part c f))).card:ℝ))
    (hCheap : ∀ f∈W,sparsePricePressure part ordinary x (fun f a => q a<q f) f≤3*h)
    (H : E→Finset E) (hH : ∀ f∈W,rankLoad z (H f)≤k-8*h)
    (hClass : ∀ f∈W,∀ c a,a∈sparseOrdinaryFiber part ordinary c f →
      (sparseBlockedColors r P a).card=1 → q f≤q a → a∈T ∨ a∈H f) :
    4*h*(W.card:ℝ)≤sparseOrdinarySlack part ordinary P x+
      4*sparseLiteralOverlap r P x+rankLoad z T+
      (rankLoad x (sparseLiteralClosure r P)-rankLoad z (sparseLiteralClosure r P)) := by
  classical
  let F := sparseOrdinaryRows part ordinary W
  let V := sparseOrdinaryRows part ordinary P
  let U := sparseLiteralClosure r P
  let deg (a : E) := (sparseBlockedColors r P a).card
  let fib (i : E×C) := sparseOrdinaryFiber part ordinary i.2 i.1
  let hit (i : E×C) (a : E) := a∈fib i
  let cheap (i : E×C) (a : E) := hit i a ∧ q a<q i.1
  let pivot (i : E×C) (a : E) := hit i a ∧ a∈P
  let mult (i : E×C) (a : E) := hit i a ∧ 2≤deg a
  let transfer (i : E×C) (a : E) := hit i a ∧ deg a=1 ∧ a∈T
  let same (i : E×C) (a : E) := hit i a ∧ deg a=1 ∧ a∈H i.1
  let lost (i : E×C) (a : E) := hit i a ∧ deg a=1
  let δ (a : E) := x a-z a
  let count (w : E→ℝ) (p : E×C→E→Prop) := ∑ i∈F,rankLoad w (Finset.univ.filter (p i))
  have hFW (i : E×C) (hi : i∈F) : i.1∈W := (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
  have hFP (i : E×C) (hi : i∈F) : i.1∈P := hW (hFW i hi)
  have hFV : F⊆V := fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hFP i hi,Finset.mem_univ _⟩,(Finset.mem_filter.mp hi).2⟩
  have hu (i : E×C) : rankLoad x (fib i)≤1 :=
    sparse_ordinary_fiber_unit r part loc hR h0 ordinary hOrd x hX i.2 i.1
  have hDU (i : E×C) (hi : i∈F) (a : E) (ha : hit i a) : a∈U := by
    have hb := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ordinary hOrd P i.2 i.1 (hFP i hi) a ha
    exact Finset.mem_biUnion.mpr ⟨i.2,Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩
  have hwδ (a : E) : 0≤δ a := sub_nonneg.mpr (hz a).2
  have hAll : ∑ i∈F,rankLoad x (fib i)≤
      count x cheap+count x pivot+count x mult+count z transfer+count z same+count δ lost := by
    unfold count rankLoad
    simp only [Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hh : (∑ a∈fib i,x a)=∑ a : E,if hit i a then x a else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp [hit]
    rw [hh]
    apply Finset.sum_le_sum
    intro a _
    have hN := hx a
    have hZ := (hz a).1
    have hδ := hwδ a
    dsimp only [cheap,pivot,mult,transfer,same,lost]
    by_cases ha : hit i a
    · simp only [ha,true_and,if_true]
      change x a≤(if q a<q i.1 then x a else 0)+(if a∈P then x a else 0)+
        (if 2≤deg a then x a else 0)+(if deg a=1∧a∈T then z a else 0)+
        (if deg a=1∧a∈H i.1 then z a else 0)+(if deg a=1 then x a-z a else 0)
      apply sparse_ledger_scalar _ _ _ _ _ _ (x a) (z a) hN hZ (hz a).2
      by_cases hC : q a<q i.1
      · exact Or.inl hC
      by_cases hP' : a∈P
      · exact Or.inr (Or.inl hP')
      by_cases hM : 2≤deg a
      · exact Or.inr (Or.inr (Or.inl hM))
      have hPos : 0<deg a := Finset.card_pos.mpr ((sparse_blocked_nonempty_iff r P a).mpr (hDU i hi a ha))
      have hD : deg a=1 := by omega
      refine Or.inr (Or.inr (Or.inr ⟨hD,?_⟩))
      rcases hClass i.1 (hFW i hi) i.2 a ha hD (le_of_not_gt hC) with hT|hH
      · exact Or.inl ⟨hD,hT⟩
      · exact Or.inr ⟨hD,hH⟩
    · simp [ha]
  have hMult := (sparse_true_ordinary_count_excluding_noncontacts r hr part loc hR h0 ordinary hOrd
      P hP F hFP mult (fun i _ a ha => ha.1) x hx).2 (fun _ _ _ ha => ha.2)
  have hTr := (sparse_true_ordinary_count_excluding_noncontacts r hr part loc hR h0 ordinary hOrd
      P hP F hFP transfer (fun i _ a ha => ha.1) z (fun e => (hz e).1)).1 T
      (fun _ _ _ ha => ⟨ha.2.2,ha.2.1⟩)
  have hL := (sparse_true_ordinary_count_excluding_noncontacts r hr part loc hR h0 ordinary hOrd
      P hP F hFP lost (fun i _ a ha => ha.1) δ hwδ).1 U
      (fun i hi a ha => ⟨hDU i hi a ha.1,ha.2⟩)
  change count δ lost≤rankLoad δ U at hL
  have hLoss : rankLoad δ U=rankLoad x U-rankLoad z U := Finset.sum_sub_distrib
  rw [hLoss] at hL
  have hPv : count x pivot≤k*rankLoad x P := by
    apply sparse_counted_support_charge F pivot P x hx k
    · intro a _
      have hh := (sparse_true_ordinary_multiplicity r hr part loc hR h0 ordinary hOrd
        P hP F hFP pivot a (fun _ _ ha => ha.1)).trans (Finset.card_le_univ _)
      rw [← hK]
      exact_mod_cast hh
    · intro a ha
      have hh : @Finset.filter (E×C) (fun i => pivot i a) (fun i => Classical.propDecidable (pivot i a)) F=∅ := by
        ext i
        simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
        exact fun h => ha h.2.2
      rw [hh,Finset.card_empty,Nat.cast_zero]
  have hRho : (k-1)*rankLoad x P≤sparseLiteralOverlap r P x := by
    have hN : (Finset.univ : Finset C).Nonempty := ⟨Classical.choice inferInstance,Finset.mem_univ _⟩
    have hh := sparse_pivot_overlap_lower Finset.univ hN r P x hx
    rw [sparse_rank_closure_overlap_identity] at hh
    have hC : (0:ℕ)<Fintype.card C := Fintype.card_pos
    rw [Finset.card_univ,Nat.cast_sub hC,Nat.cast_one,hK] at hh
    exact hh
  have hPv' : count x pivot≤2*sparseLiteralOverlap r P x := by
    have hh := mul_le_mul_of_nonneg_right (show k≤2*(k-1) by linarith) (Finset.sum_nonneg (s := P) (fun e _ => hx e))
    change k*rankLoad x P≤2*(k-1)*rankLoad x P at hh
    linarith only [hPv,hh,hRho]
  let Wfull := W.product (Finset.univ : Finset C)
  have hSub : F⊆Wfull := Finset.filter_subset _ _
  have hPrice : count x cheap≤(3*h)*(W.card:ℝ) := by
    let ff (i : E×C) := rankLoad x (@Finset.filter E (cheap i) (fun e => Classical.propDecidable (cheap i e)) Finset.univ)
    have hh : count x cheap≤∑ i∈Wfull,ff i := by
      change (∑ i∈F,ff i)≤_
      apply Finset.sum_le_sum_of_subset_of_nonneg hSub
      exact fun i _ _ => Finset.sum_nonneg (fun e _ => hx e)
    have hh' := hh.trans_eq (Finset.sum_product W Finset.univ ff)
    have hf (f : E) : (∑ c : C,ff (f,c))=sparsePricePressure part ordinary x (fun f a => q a<q f) f := by
      unfold sparsePricePressure
      apply Finset.sum_congr rfl
      intro c hc
      apply congrArg (rankLoad x)
      ext a
      simp [ff,cheap,hit,fib]
    simp only [hf] at hh'
    exact hh'.trans ((Finset.sum_le_sum (fun f hf => hCheap f hf)).trans_eq (by simp [mul_comm]))
  have hSame : count z same≤(k-8*h)*(W.card:ℝ) := by
    let ff (i : E×C) := rankLoad z (@Finset.filter E (same i) (fun e => Classical.propDecidable (same i e)) Finset.univ)
    let ff' (i : E×C) := rankLoad z (@Finset.filter E (same i) (fun a => Classical.propDecidable (same i a)) Finset.univ)
    have hF1 : count z same≤∑ i∈Wfull,ff i := by
      change (∑ i∈F,ff i)≤_
      apply Finset.sum_le_sum_of_subset_of_nonneg hSub
      exact fun i _ _ => Finset.sum_nonneg (fun e _ => (hz e).1)
    apply (hF1.trans_eq (Finset.sum_product W Finset.univ ff)).trans
    have hBound (f : E) (hf : f∈W) : (∑ c : C,ff (f,c))≤k-8*h := by
      have hh := (sparse_true_ordinary_count_excluding_noncontacts r hr part loc hR h0 ordinary hOrd
        P hP (({f}:Finset E).product Finset.univ)
        (fun i hi => hW ((Finset.mem_singleton.mp (Finset.mem_product.mp hi).1).symm ▸ hf))
        same (fun i _ a ha => ha.1) z (fun e => (hz e).1)).1 (H f) (fun i hi a ha =>
          ⟨(Finset.mem_singleton.mp (Finset.mem_product.mp hi).1) ▸ ha.2.2,ha.2.1⟩)
      change (∑ i∈({f}:Finset E).product Finset.univ,ff' i)≤_ at hh
      have hProd := Finset.sum_product ({f}:Finset E) Finset.univ ff'
      simp only [Finset.sum_singleton] at hProd
      have hh' := hProd.symm.trans_le hh
      have he (i : E×C) : ff i=ff' i := by
        apply congrArg (rankLoad z)
        ext a
        simp only [Finset.mem_filter]
      simpa only [he] using hh'.trans (hH f hf)
    exact (Finset.sum_le_sum hBound).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul,mul_comm])
  have hN : (k-h)*(W.card:ℝ)≤(F.card:ℝ) := by
    have hc : (F.card:ℝ)=∑ f∈W,((Finset.univ.filter (fun c => ordinary (c,part c f))).card:ℝ) := by
      let fO (i : E×C) : ℝ := if ordinary (i.2,part i.2 i.1) then 1 else 0
      have hCard : (F.card:ℝ)=∑ i∈Wfull,fO i := by
        unfold fO
        rw [← Finset.sum_filter]
        simp [F,sparseOrdinaryRows,Wfull]
      refine (hCard.trans (Finset.sum_product W Finset.univ fO)).trans ?_
      apply Finset.sum_congr rfl
      intro f _
      unfold fO
      rw [← Finset.sum_filter]
      simp
    rw [hc,mul_comm (k-h),← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum hOrdN
  have hS : (F.card:ℝ)≤sparseOrdinarySlack part ordinary P x+(∑ i∈F,rankLoad x (fib i)) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hFV
      (fun i _ _ => sub_nonneg.mpr (hu i))
    change (∑ i∈F,(1-rankLoad x (fib i)))≤sparseOrdinarySlack part ordinary P x at hh
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    linarith only [hh]
  change count x mult≤2*sparseLiteralOverlap r P x at hMult
  change count z transfer≤rankLoad z T at hTr
  linarith only [hN,hS,hAll,hPrice,hSame,hPv',hMult,hTr,hL]

#print axioms sparse_literal_low_pivot_charge
end
end MatroidBounds
