import Suite.FranklV22YZLateS30Row2AdaptiveUpperBase
namespace FranklV22YZLateS30Row2AdaptiveUpper
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem upper_blockC_exact : (List.range' 9 5).all adaptiveUpper=true := by native_decide
end FranklV22YZLateS30Row2AdaptiveUpper
#print axioms FranklV22YZLateS30Row2AdaptiveUpper.upper_blockC_exact
