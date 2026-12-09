-- trureturing-ref: dd06a8dfa44d985b88bc969d27ca6029e9092e9c
import Target
import D5.S3.Arith.Congruence.QuadraticRectangles.CalderonRectangularCongruence

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp T N h A B C D hC hD hA hB
  letI : Fact (CalderonReciprocalMoments.Admissible p T N) := ⟨h⟩
  exact CalderonRectangles.conjecture64 p T N A B C D hC hD hA hB
