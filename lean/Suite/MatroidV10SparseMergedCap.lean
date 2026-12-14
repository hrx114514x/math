import Suite.MatroidV10RigidityExactPlane
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- The FKS row capacity can be charged to every duplicate of a line
rather than merely the selected label. -/
theorem sparse_duplicate_line_cap
    (edge : E → Finset V) (x : E → ℝ) (hx : x∈FKS.fracSet edge)
    (hi : ∀ e f,∃ v,v∈edge e ∧ v∈edge f) (e : E) :
    (∑ f : E,x f) + (((edge e).card-1:ℕ):ℝ) *
        rankLoad x (Finset.univ.filter (fun f => edge f=edge e)) ≤ (edge e).card := by
  classical
  let m (f : E) := ((edge e).filter (fun v => v∈edge f)).card
  have hRow : (∑ v ∈ edge e,rankLoad x (FKS.vertexRow edge v)) =
      ∑ f : E, (m f:ℝ)*x f := by
    simp only [rankLoad,FKS.vertexRow,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hCap : (∑ v ∈ edge e, rankLoad x (FKS.vertexRow edge v)) ≤ (edge e).card := by
    simpa using Finset.sum_le_sum (s := edge e) (fun v _ => hx.2 v)
  have hlow (f : E) : 1≤m f := Finset.card_pos.mpr ((hi e f).imp (fun v h => by simpa using h))
  have hDouble : (∑ f : E,x f) + (((edge e).card-1:ℕ):ℝ) *
      rankLoad x (Finset.univ.filter (fun f => edge f=edge e)) ≤ ∑ f : E,(m f:ℝ)*x f := by
    unfold rankLoad
    rw [Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro f hf
    by_cases he : edge f=edge e
    · rw [if_pos he]
      have hSelf : (edge e).filter (fun v => v∈edge e) = edge e :=
        Finset.filter_eq_self.mpr (fun _ h => h)
      have hMe : m f=(edge e).card := by simp only [m,he,hSelf]
      have hCard : 1≤(edge e).card := by simpa only [m,hSelf] using hlow e
      rw [hMe,Nat.cast_sub hCard,Nat.cast_one]
      ring_nf
      exact le_rfl
    · rw [if_neg he,add_zero]
      have hL : (1:ℝ)≤m f := by exact_mod_cast hlow f
      simpa using mul_le_mul_of_nonneg_right hL (hx.1 f)
  exact hDouble.trans (hRow ▸ hCap)

#print axioms sparse_duplicate_line_cap
end
end MatroidBounds
