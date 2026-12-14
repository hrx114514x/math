import Suite.FKSGroupCapacityGainSharpGeometry
import Suite.FKSGroupCapacityOptimalFace

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem supported_plane_uniform_discount_total (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x) :
    (∑ e,discount S.k*x e)=1 := by
  have Hk : (S.k:ℝ)≠0 := by exact_mod_cast (show S.k≠0 by have := S.two_le; omega)
  have HR : rankFactor S.k≠0 := (rankFactor_pos (by have := S.two_le; omega)).ne'
  have H : rankFactor S.k*(S.k:ℝ)=(S.k:ℝ)*((S.k:ℝ)-1)+1 := by
    unfold rankFactor
    field_simp
    <;> ring
  simp_rw [S.weight_exact]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,S.label_count,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by have := S.two_le; omega : 1≤S.k),Nat.cast_one,← H]
  unfold discount
  field_simp
  <;> ring

theorem enlarged_plane_discount_total (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x)
    (special : E) :
    (∑ e,discount (enlargePlaneLine ed special e).card*x e)=
      1-(discount S.k-discount (S.k+1))/(S.k:ℝ) := by
  classical
  have HE := Finset.sum_erase_add (Finset.univ : Finset E)
    (fun e => discount (enlargePlaneLine ed special e).card*x e) (Finset.mem_univ special)
  have HS := Finset.sum_erase_add (Finset.univ : Finset E) (fun e => discount S.k*x e)
    (Finset.mem_univ special)
  rw [supported_plane_uniform_discount_total ed x S] at HS
  have hOther : (∑ e∈(Finset.univ : Finset E).erase special,
      discount (enlargePlaneLine ed special e).card*x e)=
      (∑ e∈(Finset.univ : Finset E).erase special,discount S.k*x e) := by
    apply Finset.sum_congr rfl
    intro e he
    rw [enlargePlaneLine_rank,if_neg (Finset.mem_erase.mp he).1,S.rank_exact,add_zero]
  dsimp only at HE HS
  rw [hOther,enlargePlaneLine_rank,if_pos rfl,S.rank_exact,S.weight_exact] at HE
  rw [S.weight_exact] at HS
  have HA : (discount S.k-discount (S.k+1))/(S.k:ℝ)=
      discount S.k*(1/(S.k:ℝ))-discount (S.k+1)*(1/(S.k:ℝ)) := by ring
  rw [HA]
  linarith only [HE,HS]

theorem rankFactor_gap_upper (k : ℕ) (hk : 2≤k) :
    rankFactor (k+1)-rankFactor k≤1 := by
  unfold rankFactor
  rw [Nat.cast_add,Nat.cast_one]
  have hK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have h := one_div_le_one_div_of_le hK (show (k:ℝ)≤(k:ℝ)+1 by linarith)
  linarith only [h]

theorem rankDiscount_gap_over_rank_le (k : ℕ) (hk : 2≤k) :
    (discount k-discount (k+1))/(k:ℝ)≤2/(k:ℝ)^3 := by
  let r := rankFactor k
  let s := rankFactor (k+1)
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith only [hK]
  have hr : 0<r := rankFactor_pos (by omega)
  have hs : 0<s := rankFactor_pos (by omega)
  have Hrl : (k:ℝ)/2≤r := by
    unfold r rankFactor
    have H' : 0≤(1:ℝ)/k := div_nonneg one_pos.le hk0.le
    linarith only [hK,H']
  have Hsl : (k:ℝ)≤s := by
    unfold s rankFactor
    rw [Nat.cast_add,Nat.cast_one]
    have H' : 0≤(1:ℝ)/((k:ℝ)+1) := by positivity
    linarith only [H']
  have HG : s-r≤1 := rankFactor_gap_upper k hk
  have Heq : discount k-discount (k+1)=(s-r)/(r*s) := by
    change (1:ℝ)/r-1/s=(s-r)/(r*s)
    field_simp
    <;> ring
  have hrs : 0<r*s := mul_pos hr hs
  have hmul : (k:ℝ)^2≤2*(r*s) := by
    have Hm := mul_le_mul Hrl Hsl hk0.le hr.le
    nlinarith only [Hm]
  have hdiff : discount k-discount (k+1)≤2/(k:ℝ)^2 := by
    rw [Heq]
    calc
      (s-r)/(r*s) ≤ 1/(r*s) := div_le_div_of_nonneg_right HG hrs.le
      _ ≤ 2/(k:ℝ)^2 := by
        exact (div_le_div_iff₀ hrs (pow_pos hk0 _)).mpr (by simpa using hmul)
  calc
    _ ≤ (2/(k:ℝ)^2)/(k:ℝ) := div_le_div_of_nonneg_right hdiff hk0.le
    _ = _ := by rw [div_div,← pow_succ]

/-- The total target shortfall in the one-private-point obstruction
is at most 2/k³. No asymptotic estimate is carried as an assumption. -/
theorem enlarged_plane_deficit_le_rank_cubed (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x)
    (special : E) :
    1-∑ e,discount (enlargePlaneLine ed special e).card*x e ≤ 2/(S.k:ℝ)^3 := by
  rw [enlarged_plane_discount_total,sub_sub_cancel]
  exact rankDiscount_gap_over_rank_le S.k S.two_le

#print axioms enlarged_plane_discount_total
#print axioms enlarged_plane_deficit_le_rank_cubed
end
end FKS
