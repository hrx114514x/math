import Suite.FKSSamplingCapacityCircleStep

namespace FKS

/-- The source's free-capacity rule on literal integer tickets. Constant
capacity case counts no special high atoms; positive-load case allows
a full special slot (u=D), covering integral loads without a zero slot. -/
theorem cap_grid_circle_ticket_demand (D cap count whole special bigMass newMass highMass : ℕ)
    (hcount : count≤cap)
    (hlayout : (count=0 ∧ bigMass=0) ∨ (count=whole+1 ∧ bigMass=whole*D+special))
    (hload : bigMass+newMass≤cap*D)
    (hhigh : count≠0→D≤special+highMass) :
    newMass≤(cap-count)*D+highMass := by
  have hm : cap*D=(cap-count)*D+count*D := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hcount]
  rcases hlayout with ⟨h0,hb⟩|⟨hc,hb⟩
  · simp only [h0,Nat.sub_zero]
    omega
  · have hpos : count≠0 := by omega
    have HH := hhigh hpos
    have HE : count*D=whole*D+D := by rw [hc,Nat.add_mul,one_mul]
    omega

#print axioms cap_grid_circle_ticket_demand
end FKS
