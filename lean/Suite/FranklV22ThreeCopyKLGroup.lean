import Suite.FranklV22ThreeCopyBinaryPinsker
import Mathlib.Analysis.Convex.Jensen

namespace FranklV22ThreeCopyKLGroup
open Finset Set Real
noncomputable section
variable {A : Type*}

def term (p q : ℝ) : ℝ := p*log (p/q)

theorem term_log {p q : ℝ} (hp : 0≤p) (hq : 0<q) :
    term p q = p*log p-p*log q := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp [term]
  · rw [term,log_div hp.ne' hq.ne',mul_sub]

theorem normalized_term {p q : ℝ} (hq : 0<q) :
    q*((p/q)*log (p/q))=term p q := by
  unfold term
  rw [←mul_assoc,mul_div_cancel₀ _ hq.ne']

/-- Log-sum inequality for a single finite group, including p-zero atoms.
No sum normalization other than the group's reference mass is needed. -/
theorem kl_group (S : Finset A) (p q : A→ℝ)
    (hp : ∀ i∈S,0≤p i) (hq : ∀ i∈S,0<q i)
    (hQ : 0<∑ i∈S,q i) :
    term (∑ i∈S,p i) (∑ i∈S,q i)≤∑ i∈S,term (p i) (q i) := by
  let Q := ∑ i∈S,q i
  let w := fun i => q i/Q
  let r := fun i => p i/q i
  have hw (i : A) (hi : i∈S) : 0≤w i := div_nonneg (hq i hi).le hQ.le
  have hW : ∑ i∈S,w i=1 := by unfold w Q; rw [←sum_div,div_self hQ.ne']
  have hr (i : A) (hi : i∈S) : r i∈Ici (0:ℝ) := div_nonneg (hp i hi) (hq i hi).le
  have hh := strictConvexOn_mul_log.convexOn.map_sum_le (t:=S) (w:=w) (p:=r) hw hW hr
  change (∑ i∈S,w i*r i)*log (∑ i∈S,w i*r i) ≤∑ i∈S,w i*(r i*log (r i)) at hh
  have hmean : (∑ i∈S,w i*r i)=(∑ i∈S,p i)/Q := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    unfold w r
    field_simp [(hq i hi).ne',hQ.ne']
    ring
  rw [hmean] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hQ.le
  rw [normalized_term hQ,mul_sum] at hh'
  apply hh'.trans_eq
  apply sum_congr rfl
  intro i hi
  rw [←mul_assoc]
  unfold w
  rw [mul_div_cancel₀ _ hQ.ne']
  exact normalized_term (hq i hi)

end
end FranklV22ThreeCopyKLGroup
#print axioms FranklV22ThreeCopyKLGroup.kl_group
