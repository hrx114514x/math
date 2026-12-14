import Suite.FranklV22YZLateTwoRootRaw

namespace FranklV22YZLateTwoRootRaw
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)

noncomputable def mixRaw (k d m a r δ x : ℝ) :=
  min (priceRaw k d m a x) (δ/m+priceRaw k d m r x)

theorem original_D2_actual_raw_comparison {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w q : C→I→ℝ) (m k τ δ b d : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j, ∑ i,w j i=1)
    (hq : ∀ j i,q j i∈Set.Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*q j i)=m)
    (m0 : 0<m) (d0 : 0<d) (r : m^2*τ^2>δ*b)
    (bd : ∀ x∈Set.Icc (0:ℝ) 1, x<d→0≤Bk k (x*x))
    (cross : ∀ a∈({m*τ,sqrt (m^2*τ^2-δ*b)} : Set ℝ), ∀ x y : ℝ,
      x∈Set.Icc 0 1→y∈Set.Icc 0 1→
      Bk k (x*x)+Bk k (y*y)-2*Bk k (x*y)≤(rRaw k d a x+rRaw k d a y)^2) :
    let c : C→ℝ := fun j=>∑ i,w j i*q j i
    let u : C→ℝ := fun j=>∑ l,w j l*(∑ i,w j i*bitEntropy (q j l*q j i))
    let lo := sqrt (m^2*τ^2-δ*b)/m
    let variance := (∑ j,v j*(c j)^2)-m^2
    k-τ^2+(∑ j,v j*(∑ i,w j i*(q j i/m)*mixRaw k d m τ lo δ (q j i)))≤
      ((∑ j,v j*u j)-k*variance-δ*(∑ j,v j*max 0 (b-c j)))/m^2 := by
  classical
  dsimp only
  let c : C→ℝ := fun j=>∑ i,w j i*q j i
  let u : C→ℝ := fun j=>∑ l,w j l*(∑ i,w j i*bitEntropy (q j l*q j i))
  let tminus := sqrt (m^2*τ^2-δ*b)
  let lo := tminus/m
  let g := mixRaw k d m τ lo δ
  have AG : m*lo=tminus := by unfold lo; field_simp [m0.ne']
  have SQ : tminus^2=(m*τ)^2-δ*b := by
    unfold tminus
    rw [sq_sqrt (sub_nonneg.mpr r.le)]
    ring
  have L {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) (a : ℝ) :
      m*x*priceRaw k d m a x=ellRaw k d (m*a) x+(m*a)^2 := by
    by_cases Z : x=0
    · subst x
      simp only [mul_zero,zero_mul,ellRaw,rRaw,if_pos d0,Bk,bitEntropy_eq_bin,binEntropy_zero,
        sub_zero,zero_sub,sqrt_zero,sq_abs,neg_sq,neg_add_cancel]
    · exact raw_price_identity m0 (lt_of_le_of_ne hx.1 (Ne.symm Z)) (bd x hx)
  have P₁ {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
      m*x*g x≤ellRaw k d (m*τ) x+(m*τ)^2 := by
    rw [←L hx τ]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg m0.le hx.1)
  have P₂ {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
      m*x*g x≤ellRaw k d tminus x+tminus^2+δ*x := by
    have Q := mul_le_mul_of_nonneg_left
      (min_le_right (priceRaw k d m τ x) (δ/m+priceRaw k d m lo x)) (mul_nonneg m0.le hx.1)
    have E : m*x*(δ/m+priceRaw k d m lo x)=ellRaw k d tminus x+tminus^2+δ*x := by
      rw [mul_add,L hx lo,AG]
      field_simp [m0.ne']
      ring
    exact Q.trans_eq E
  let U : C→ℝ := fun j=>∑ l,w j l*(∑ i,w j i*Bk k (q j l*q j i))
  have UE (j : C) : U j=u j-k*(c j)^2 := by
    have F (l i : I) : w j i*Bk k (q j l*q j i)=
        w j i*bitEntropy (q j l*q j i)-(k*q j l)*(w j i*q j i) := by unfold Bk; ring
    have H (l : I) : (∑ i,w j i*Bk k (q j l*q j i))=
        (∑ i,w j i*bitEntropy (q j l*q j i))-(k*q j l)*c j := by
      simp only [F,Finset.sum_sub_distrib,←Finset.mul_sum,c]
    have R (l : I) : w j l*((∑ i,w j i*bitEntropy (q j l*q j i))-(k*q j l)*c j)=
        w j l*(∑ i,w j i*bitEntropy (q j l*q j i))-(k*c j)*(w j l*q j l) := by ring
    change (∑ l,w j l*(∑ i,w j i*Bk k (q j l*q j i)))=_
    simp only [H,R,Finset.sum_sub_distrib]
    rw [←Finset.mul_sum]
    change u j-k*c j*c j=u j-k*(c j)^2
    ring
  have Cell (j : C) :
      (∑ i,w j i*(m*q j i*g (q j i)))≤U j-δ*max 0 (b-c j)+(m*τ)^2 := by
    have N (a : ℝ) (A : a∈({m*τ,tminus} : Set ℝ)) :
        (∑ i,w j i*ellRaw k d a (q j i))≤U j :=
      raw_actual_cell_minorant k d a (c j) (w j) (q j) (hw0 j) (hw j) rfl (hq j) (cross a A)
    by_cases B : b≤c j
    · rw [max_eq_left (sub_nonpos.mpr B),mul_zero,sub_zero]
      have S := Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (P₁ (hq j i)) (hw0 j i)
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hw,one_mul] at S
      exact S.trans (add_le_add_right (N _ (by simp)) _)
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge B))]
      have S := Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (P₂ (hq j i)) (hw0 j i)
      have E (i : I) : w j i*(δ*q j i)=δ*(w j i*q j i) := by ring
      simp only [mul_add,Finset.sum_add_distrib,E,←Finset.sum_mul,hw,one_mul,←Finset.mul_sum,←show (∑ i,w j i*q j i)=c j from rfl] at S
      have R := N tminus (by simp)
      rw [SQ] at S
      linarith
  have J := Finset.sum_le_sum (s:=Finset.univ) fun j _=>mul_le_mul_of_nonneg_left (Cell j) (hv0 j)
  have E (j : C) : v j*(∑ i,w j i*(m*q j i*g (q j i)))=
      m^2*(v j*(∑ i,w j i*(q j i/m)*g (q j i))) := by
    have H : (∑ i,w j i*(m*q j i*g (q j i)))=
        m^2*(∑ i,w j i*(q j i/m)*g (q j i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [m0.ne']
      ring
    rw [H]; ring
  simp only [E,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.sum_mul,hv,one_mul,UE] at J
  have X : (m*τ)^2=m^2*τ^2 := by ring
  have F (j : C) : v j*(k*(c j)^2)=k*(v j*(c j)^2) := by ring
  have G (j : C) : v j*(δ*max 0 (b-c j))=δ*(v j*max 0 (b-c j)) := by ring
  simp only [X,F,G,←Finset.mul_sum] at J
  apply (le_div_iff₀ (pow_pos m0 _)).2
  change (k-τ^2+∑ j,v j*(∑ i,w j i*(q j i/m)*g (q j i)))*m^2≤
    (∑ j,v j*u j)-k*((∑ j,v j*(c j)^2)-m^2)-δ*(∑ j,v j*max 0 (b-c j))
  linarith only [J]

end FranklV22YZLateTwoRootRaw
#print axioms FranklV22YZLateTwoRootRaw.original_D2_actual_raw_comparison
