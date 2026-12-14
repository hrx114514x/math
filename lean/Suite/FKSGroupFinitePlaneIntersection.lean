import Suite.FKSGroupFinitePlaneChart

namespace FKS
namespace FinitePlaneChart
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem slope_slope_intersection (m c n d : K)
    (H : (m,c)≠(n,d)) :
    ∃! p : Datum K,incident p (.inl (m,c)) ∧ incident p (.inl (n,d)) := by
  classical
  by_cases hM : m=n
  · subst n
    have hCD : c≠d := fun h => H (congrArg (Prod.mk m) h)
    refine ⟨.inr (some m),by simp [incident],?_⟩
    intro p hp
    rcases p with ⟨a,b⟩|(_|u)
    · change m*a+c=b ∧ m*a+d=b at hp
      exact (hCD (by linear_combination hp.1 - hp.2)).elim
    · simp [incident] at hp
    · change u=m ∧ u=m at hp
      simp [hp.1]
  · let a := (d-c)/(m-n)
    let b := m*a+c
    have hD : m-n≠0 := sub_ne_zero.mpr hM
    have HA : (m-n)*a=d-c := by
      dsimp [a]
      rw [mul_div_cancel₀ _ hD]
    have HB : n*a+d=b := by dsimp [b]; linear_combination -HA
    refine ⟨.inl (a,b),⟨rfl,HB⟩,?_⟩
    intro p hp
    rcases p with ⟨u,v⟩|(_|u)
    · change m*u+c=v ∧ n*u+d=v at hp
      have HE : (m-n)*u=(m-n)*a := by linear_combination hp.1 - hp.2 - HA
      have hu : u=a := mul_left_cancel₀ hD HE
      subst u
      simp [b,← hp.1]
    · simp [incident] at hp
    · change u=m ∧ u=n at hp
      exact (hM (hp.1.symm.trans hp.2)).elim

theorem slope_vertical_intersection (m c a : K) :
    ∃! p : Datum K,incident p (.inl (m,c)) ∧ incident p (.inr (some a)) := by
  refine ⟨.inl (a,m*a+c),⟨rfl,rfl⟩,?_⟩
  intro p hp
  rcases p with ⟨u,v⟩|(_|u)
  · change m*u+c=v ∧ u=a at hp
    simp [hp.2,← hp.1]
  · simp [incident] at hp
  · simp [incident] at hp

theorem slope_infinity_intersection (m c : K) :
    ∃! p : Datum K,incident p (.inl (m,c)) ∧ incident p (.inr none) := by
  refine ⟨.inr (some m),by simp [incident],?_⟩
  intro p hp
  rcases p with ⟨u,v⟩|(_|u) <;> simp [incident] at hp ⊢
  exact hp

theorem vertical_vertical_intersection (a b : K) (hab : a≠b) :
    ∃! p : Datum K,incident p (.inr (some a)) ∧ incident p (.inr (some b)) := by
  refine ⟨.inr none,by simp [incident],?_⟩
  intro p hp
  rcases p with ⟨u,v⟩|(_|u)
  · change u=a ∧ u=b at hp
    exact (hab (hp.1.symm.trans hp.2)).elim
  · rfl
  · simp [incident] at hp

theorem vertical_infinity_intersection (a : K) :
    ∃! p : Datum K,incident p (.inr (some a)) ∧ incident p (.inr none) := by
  refine ⟨.inr none,by simp [incident],?_⟩
  intro p hp
  rcases p with ⟨u,v⟩|(_|u) <;> simp [incident] at hp ⊢

theorem lines_intersect_unique (e f : Datum K) (H : e≠f) :
    ∃! p : Datum K,incident p e ∧ incident p f := by
  rcases e with ⟨m,c⟩|(_|a) <;> rcases f with ⟨n,d⟩|(_|b)
  · exact slope_slope_intersection m c n d (fun h => H (congrArg Sum.inl h))
  · exact slope_infinity_intersection m c
  · exact slope_vertical_intersection m c b
  · simpa only [and_comm] using slope_infinity_intersection n d
  · exact (H rfl).elim
  · simpa only [and_comm] using vertical_infinity_intersection b
  · simpa only [and_comm] using slope_vertical_intersection n d a
  · exact vertical_infinity_intersection a
  · exact vertical_vertical_intersection a b (fun h => H (congrArg (fun z => Sum.inr (some z)) h))

theorem line_intersection_card (e f : Datum K) (H : e≠f) : (line e∩line f).card=1 := by
  classical
  obtain ⟨p,hp,hP⟩ := lines_intersect_unique e f H
  apply Finset.card_eq_one.mpr
  refine ⟨p,?_⟩
  ext q
  simp only [Finset.mem_inter,mem_line,Finset.mem_singleton]
  exact ⟨fun h => hP q h,fun h => h.symm ▸ hp⟩

theorem points_line_unique (p q : Datum K) (H : p≠q) :
    ∃! e, p∈line e ∧ q∈line e := by
  obtain ⟨a,ha,hA⟩ := lines_intersect_unique (dual p) (dual q)
    (dual_involutive.injective.ne H)
  refine ⟨dual a,?_,?_⟩
  · constructor
    · apply (mem_line _ _).mpr
      have HH := (dual_incident a (dual p)).mp ha.1
      rwa [dual_involutive] at HH
    · apply (mem_line _ _).mpr
      have HH := (dual_incident a (dual q)).mp ha.2
      rwa [dual_involutive] at HH
  · intro e he
    apply dual_involutive.injective
    rw [dual_involutive]
    exact hA (dual e) ⟨(dual_incident p e).mp ((mem_line _ _).mp he.1),
      (dual_incident q e).mp ((mem_line _ _).mp he.2)⟩

#print axioms lines_intersect_unique
#print axioms points_line_unique
end
end FinitePlaneChart
end FKS
