import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

namespace PPTRank
section
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Coordinate description of an affine line. -/
def affineLine (o d : A) : Set A := {z | ∃ t : K, z = o + t • d}

private theorem line_difference {o d x y : A}
    (hx : x ∈ affineLine (K := K) o d) (hy : y ∈ affineLine (K := K) o d) :
    ∃ t : K, x - y = t • d := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by rw [sub_smul]; abel⟩

private theorem li_three_coeff_zero {v w z : A} (h : LinearIndependent K ![v,w,z])
    {a b c : K} (he : a • v + b • w + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' := Fintype.linearIndependent_iff.mp h ![a,b,c]
    (by simpa [Fin.sum_univ_three,add_assoc] using he)
  exact ⟨by simpa using h' 0,by simpa using h' 1,by simpa using h' 2⟩

/-- A line meeting three lines through p with linearly independent directions
itself contains p. This is the final affine-geometry part of the concurrency
argument in three-by-n.tex, after the analytic exclusion of skew pairs. -/
theorem line_meeting_independent_pencil {p o d v w z : A}
    (h : LinearIndependent K ![v,w,z])
    (h0 : ∃ x, x ∈ affineLine (K := K) p v ∧ x ∈ affineLine (K := K) o d)
    (h1 : ∃ x, x ∈ affineLine (K := K) p w ∧ x ∈ affineLine (K := K) o d)
    (h2 : ∃ x, x ∈ affineLine (K := K) p z ∧ x ∈ affineLine (K := K) o d) :
    p ∈ affineLine (K := K) o d := by
  obtain ⟨_,⟨a,rfl⟩,⟨α,hα⟩⟩ := h0
  obtain ⟨_,⟨b,rfl⟩,⟨β,hβ⟩⟩ := h1
  obtain ⟨_,⟨c,rfl⟩,⟨γ,hγ⟩⟩ := h2
  by_contra hp
  have ha : a ≠ 0 := fun ha => hp ⟨α, by simpa [ha] using hα⟩
  have hb : b ≠ 0 := fun hb => hp ⟨β, by simpa [hb] using hβ⟩
  have hf (s t : K) (u : A) (hs : p + s • u = o + t • d) :
      s • u = o - p + t • d := by
    rw [show o - p + t • d = (o + t • d) - p by abel, ← hs]
    abel
  have Ga := hf a α v hα
  have Gb := hf b β w hβ
  have Gc := hf c γ z hγ
  have rel : ((β-γ)*a) • v + ((γ-α)*b) • w + ((α-β)*c) • z = 0 := by
    simp only [← smul_smul, Ga, Gb, Gc]
    module
  have ht : β = γ := sub_eq_zero.mp
    ((mul_eq_zero.mp (li_three_coeff_zero h rel).1).resolve_right ha)
  have same : b • w = c • z := by rw [Gb,Gc,ht]
  have rel₂ : (0 : K) • v + b • w + (-c) • z = 0 := by
    simp [neg_smul, same]
  exact hb (li_three_coeff_zero h rel₂).2.1

/-- A pairwise-intersecting family with three independent directions is
concurrent. No spectral or exterior-square assumptions are hidden here. -/
theorem concurrent_of_pairwise_and_three_independent {ι : Type*}
    (o d : ι → A) (i j k : ι) (hl : LinearIndependent K ![d i,d j,d k])
    (meet : ∀ i j, ∃ p, p ∈ affineLine (K := K) (o i) (d i) ∧
      p ∈ affineLine (K := K) (o j) (d j)) :
    ∃ p, ∀ l, p ∈ affineLine (K := K) (o l) (d l) := by
  obtain ⟨p,hpi,hpj⟩ := meet i j
  obtain ⟨q,hqi,hqk⟩ := meet i k
  obtain ⟨r,hrj,hrk⟩ := meet j k
  obtain ⟨a,ha⟩ := line_difference hqi hpi
  obtain ⟨b,hb⟩ := line_difference hpj hrj
  obtain ⟨c,hc⟩ := line_difference hrk hqk
  have hrel : a • d i + b • d j + c • d k = 0 := by rw [← ha, ← hb, ← hc]; abel
  have hqp : q = p := sub_eq_zero.mp (by simpa [(li_three_coeff_zero hl hrel).1] using ha)
  have hpk : p ∈ affineLine (K := K) (o k) (d k) := hqp ▸ hqk
  have translate {i : ι} {x : A}
      (hx : x ∈ affineLine (K := K) (o i) (d i))
      (hp : p ∈ affineLine (K := K) (o i) (d i)) :
      x ∈ affineLine (K := K) p (d i) := by
    obtain ⟨t,ht⟩ := line_difference hx hp
    exact ⟨t,by rw [← ht]; abel⟩
  refine ⟨p,fun l => line_meeting_independent_pencil hl ?_ ?_ ?_⟩
  · obtain ⟨x,hx,hy⟩ := meet i l
    exact ⟨x,translate hx hpi,hy⟩
  · obtain ⟨x,hx,hy⟩ := meet j l
    exact ⟨x,translate hx hpj,hy⟩
  · obtain ⟨x,hx,hy⟩ := meet k l
    exact ⟨x,translate hx hpk,hy⟩

end
#print axioms concurrent_of_pairwise_and_three_independent
end PPTRank
