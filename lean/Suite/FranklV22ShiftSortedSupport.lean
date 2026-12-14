import Suite.FranklV22ShiftMeshOptimize
namespace FranklV22ShiftSortedSupport
open Finset FranklV22ShiftMeshOptimize

theorem sorted_pair {S : Finset J} (h : S.card=2) : ∃ i j, i<j ∧ S={i,j} := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,rfl⟩
  · exact ⟨j,i,h,by ext k; simp [or_comm]⟩

theorem sorted_triple {S : Finset J} (h : S.card=3) :
    ∃ i k j, i<k ∧ k<j ∧ S={i,k,j} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with hab|hab
  · rcases lt_or_gt_of_ne hbc with hbc|hbc
    · exact ⟨a,b,c,hab,hbc,rfl⟩
    · rcases lt_or_gt_of_ne hac with hac|hac
      · exact ⟨a,c,b,hac,hbc,by ext z; simp [or_comm]⟩
      · exact ⟨c,a,b,hac,hab,by ext z; simp [or_comm,or_left_comm,or_assoc]⟩
  · rcases lt_or_gt_of_ne hac with hac|hac
    · exact ⟨b,a,c,hab,hac,by ext z; simp [or_comm,or_left_comm,or_assoc]⟩
    · rcases lt_or_gt_of_ne hbc with hbc|hbc
      · exact ⟨b,c,a,hbc,hac,by ext z; simp [or_comm,or_left_comm,or_assoc]⟩
      · exact ⟨c,b,a,hbc,hab,by ext z; simp [or_comm,or_left_comm,or_assoc]⟩

end FranklV22ShiftSortedSupport
#print axioms FranklV22ShiftSortedSupport.sorted_triple
