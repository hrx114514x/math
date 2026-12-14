import Suite.FranklV22YZSharpAffineNewDual
namespace FranklV22YZSharpAffineNewDual
open Real Set Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZEndpointCompact FranklV22YZEndpointBB
open scoped BigOperators
def negMomentPoly (x y : ℝ) (t : Choices) : ℝ :=
  let p:=x*y
  let s:=1-p
  match t with
  | (true,true) => p^2+(1+p)*s^2
  | (true,false) => x*y^2+(1-(2-x)*y*(1-y))*s
  | (false,true) => y*x^2+(1-(2-y)*x*(1-x))*s
  | (false,false) => p+x^2*(1-y)+(1-x)*y^2+(1-x)^2*(1-y)^2

theorem negMomentPoly_eq (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (t : Choices) :
    Z (Q x y) (fun i=> -assigned x y i.1 i.2 (true,true) t)=negMomentPoly x y t := by
  have xc : 0<1-x := by linarith [hx.2]
  have yc : 0<1-y := by linarith [hy.2]
  have pp : 0<x*y := mul_pos hx.1 hy.1
  have pc : 0<1-x*y := by
    have h := mul_lt_mul_of_pos_right hx.2 hy.1
    linarith [hy.2]
  have U (b : Bool) : 0<unionPr x y b := by cases b <;> simp [unionPr,pp,pc]
  have L (u v k : Bool) : 0<condUnion x y u v k := by
    cases u <;> cases v <;> cases k <;> simp [condUnion,om,hx.1,hy.1,xc,yc]
  have A (u v k : Bool) : exp (-fA x y u v k)=unionPr x y (u||v)/condUnion x y u v k := by
    unfold fA
    rw [exp_neg,exp_log (div_pos (L _ _ _) (U _)),inv_div]
  have B (u v k : Bool) : exp (-fB x y u v k)=(if k then om y v else om x u)/condUnion x y u v k := by
    have H : 0 < (if k then om y v else om x u) := by cases k <;> simp [om_pos,hx,hy]
    unfold fB
    rw [exp_neg,exp_log (div_pos (L _ _ _) H),inv_div]
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [Z,Fintype.sum_prod_type,Fintype.sum_bool,assigned,Prod.fst,Prod.snd,if_true,if_false,neg_add,exp_add,A,B] <;>
    (try simp [negMomentPoly,Q,q,om,condUnion,unionPr]) <;>
    (try simp only [B]) <;>
    (try simp [om,condUnion]) <;>
    (try field_simp [hx.1.ne',hy.1.ne',xc.ne',yc.ne']) <;> ring
#print axioms negMomentPoly_eq

theorem polynomial_constant_dual (x y k : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (hK : ∀ t : Choices, negMomentPoly x y t≤k) :
    1-k≤Jsharp2 x y := by
  have A := arbitrary_dual_lower x y hx hy (fun _=>0) (k-1) ?_
  · simpa [E] using A
  · intro t
    simp only [zero_sub]
    have P : 0<Z (Q x y) (fun i=> -assigned x y i.1 i.2 (true,true) t) := by
      apply sum_pos
      · intro i _
        exact mul_pos (Q_positive _ _ hx hy i) (exp_pos _)
      · exact ⟨(false,false),mem_univ _⟩
    have H := log_le_sub_one_of_pos P
    rw [negMomentPoly_eq x y hx hy t] at H ⊢
    linarith only [H,hK t]
#print axioms polynomial_constant_dual
end FranklV22YZSharpAffineNewDual
