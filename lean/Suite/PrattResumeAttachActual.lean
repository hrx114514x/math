import Suite.PrattResumeAttachSmallActual
import Suite.PrattResumeAttachVeryLargeActual

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattAttachWord (b : ℝ) (h : ℕ→ℕ) (q : ℕ) (w : List ℕ) : Prop :=
  q.Prime ∧ ∃ m v, w=m::v ∧ 2≤m ∧ (Real.log (q:ℝ))^b<(m:ℝ) ∧
    v≠[] ∧ prattEarlyWord b h (m*q+1) v

theorem pratt_attach_actual (b τ : ℝ) (hb : 2≤b) (hτ : 1≤τ) (hτ₂ : τ≤2)
    (h : ℕ→ℕ) (hh : ∀ q : ℕ,1≤Real.log (q:ℝ) → (h q:ℝ)≤Real.log (Real.log (q:ℝ)))
    (U₀ : ℝ)
    (HA : ∀ q : ℕ, q.Prime → 2<q → U₀≤Real.log (q:ℝ) →
      ∀ Before After : Finset (List ℕ),
      (∀ w∈Before,prattTinyBefore b q w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (∀ w∈After,prattTinyAfterEarly b q (h q) w ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
      (∑ w∈Before,prattTinyWeight τ q w)+(∑ w∈After,prattTinyWeight τ q w)≤(Real.log (q:ℝ))^(1/4:ℝ)) :
    ∃ δ L₀ : ℝ, 0<δ ∧ ∀ Q : ℕ,L₀≤Real.log (Q:ℝ) →
      ∀ S : ℕ→Finset (List ℕ), (∀ x<Q,∀ w∈S x,prattAttachWord b h (Q+1+x) w) →
      ∃ Bad : Finset ℕ,(Bad.card:ℝ)≤(Q:ℝ)*Real.exp (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ)))) ∧
      ∀ x<Q,(Q+1+x).Prime→x∉Bad→∑ w∈S x,prattAttachTrueWeight (Q+1+x) τ w≤1/32 := by
  classical
  obtain ⟨δ,L₁,hδ,H₁⟩:=pratt_attach_small_actual b τ hb hτ hτ₂ h hh U₀ HA
  obtain ⟨L₂,H₂⟩:=pratt_attach_very_large_actual b τ (1/128) (by linarith) (by linarith) (by norm_num)
  let L₀ := max (max L₁ L₂) 2
  refine ⟨δ,L₀,hδ,fun Q H S hS=>?_⟩
  let P (w : List ℕ) := Real.log (w.headD 0:ℝ)≤Real.sqrt (Real.log (Q:ℝ))
  let SM (x : ℕ) := (S x).filter P
  let BG (x : ℕ) := (S x).filter (fun w=>¬P w)
  have hSM (x : ℕ) (hx : x<Q) (w : List ℕ) (hw : w∈SM x) :
      prattAttachSmallWord b h Q (Q+1+x) w := by
    obtain ⟨hs,hp⟩:=Finset.mem_filter.mp hw
    obtain ⟨hq,m,v,rfl,hm,hM,hv,he⟩:=hS x hx w hs
    exact ⟨hq,m,v,rfl,hm,hM,hp,hv,he⟩
  obtain ⟨Bad,hBad,hSmall⟩:=H₁ Q ((le_max_left _ _).trans ((le_max_left _ _).trans H)) SM hSM
  refine ⟨Bad,hBad,fun x hx hqx hxB=>?_⟩
  let f (w : List ℕ) := (w.headD 0,w.tail)
  let A := (BG x).image f
  have hQ : 0<Q := by omega
  have hA (z : ℕ×List ℕ) (hz : z∈A) :
      2≤z.1 ∧ Real.sqrt (Real.log (Q:ℝ))<Real.log (z.1:ℝ) ∧ z.2≠[] ∧
      (prattTinyBefore b (z.1*(Q+1+x)+1) z.2 ∨ prattTinyAfterEarly b (z.1*(Q+1+x)+1)
        (h (z.1*(Q+1+x)+1)) z.2) ∧
      ∀ i ≤ z.2.length,(readPrimePath (z.1*(Q+1+x)+1) (z.2.take i)).Prime := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hs,hp⟩:=Finset.mem_filter.mp hw
    obtain ⟨hq,m,v,rfl,hm,hM,hv,he⟩:=hS x hx w hs
    exact ⟨hm,lt_of_not_ge hp,hv,he.1,he.2⟩
  have hH := H₂ Q (Q+1+x) hQ (by omega) (by omega)
    ((le_max_right _ _).trans ((le_max_left _ _).trans H)) h hh A hA
  have hInv (w : List ℕ) (hw : w∈BG x) : (f w).1::(f w).2=w := by
    have hs := (Finset.mem_filter.mp hw).1
    obtain ⟨hq,m,v,rfl,hm,hM,hv,he⟩:=hS x hx w hs
    rfl
  have hInj (u : List ℕ) (hu : u∈BG x) (v : List ℕ) (hv : v∈BG x) (E : f u=f v) : u=v := by
    rw [←hInv u hu,←hInv v hv,E]
  have Hsum : ∑ w∈BG x,prattAttachTrueWeight (Q+1+x) τ w =
      ∑ z∈A,prattAttachTrueWeight (Q+1+x) τ (z.1::z.2) := by
    unfold A
    rw [Finset.sum_image hInj]
    exact Finset.sum_congr rfl (fun w hw=>by rw [hInv w hw])
  rw [←Finset.sum_filter_add_sum_filter_not (S x) P (prattAttachTrueWeight (Q+1+x) τ)]
  change (∑ w∈SM x,_) + (∑ w∈BG x,_) ≤ _
  rw [Hsum]
  linarith only [hSmall x hx hqx hxB,hH]

#print axioms pratt_attach_actual
end
end Pratt
