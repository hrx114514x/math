import Suite.PPTIntegerInverse
namespace PPTPencilNative
open PPTIntegerInverse
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem left_all : checkAll 6 PPTPencilRounded.left := by
  unfold checkAll
  native_decide

theorem right_all : checkAll 10 PPTPencilRounded.right := by
  unfold checkAll
  native_decide

#print axioms left_all
#print axioms right_all

end PPTPencilNative
