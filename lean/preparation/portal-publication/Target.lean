import Mathlib

/-!
Quadratic-order definitions adapted from TrureTuring (Apache-2.0),
`CalderonReciprocalMoments.lean` and `CalderonRectangularCongruence.lean`.
-/

open Polynomial Filter
open scoped BigOperators QuadraticAlgebra

/-- The discriminant and inert prime hypotheses of (6.1) and (6.3). -/
def Calderon64Target.admissible (p : ℕ) [Fact p.Prime] (T N : ℤ) : Prop :=
  5 < p ∧ T ^ 2 - 4 * N < 0 ∧
    ¬ (p : ℤ) ∣ T ^ 2 - 4 * N ∧ legendreSym p (T ^ 2 - 4 * N) = -1

/-- The integral order with the distinguished root of X² − TX + N. -/
abbrev Calderon64Target.order (p : ℕ) [Fact p.Prime] (T N : ℤ) :=
  AdjoinRoot (X ^ 2 - C (T : ℤ_[p]) * X + C (N : ℤ_[p]))

/-- The local quadratic algebra, which is a field under the inertness hypotheses. -/
abbrev Calderon64Target.localAlgebra (p : ℕ) [Fact p.Prime] (T N : ℤ) :=
  QuadraticAlgebra ℚ_[p] (-(N : ℚ_[p])) (T : ℚ_[p])

noncomputable def Calderon64Target.rootToCoordinates {S : Type} [CommRing S] (T N : S) :
    AdjoinRoot (X ^ 2 - C T * X + C N) →ₐ[S] QuadraticAlgebra S (-N) T :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C T * X + C N)
    (Algebra.ofId S (QuadraticAlgebra S (-N) T)) QuadraticAlgebra.omega (by
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap])

noncomputable def Calderon64Target.coeCoordinates (p : ℕ) [Fact p.Prime] (T N : ℤ) :
    QuadraticAlgebra ℤ_[p] (-(N : ℤ_[p])) (T : ℤ_[p]) →+* Calderon64Target.localAlgebra p T N where
  toFun z := ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- The inclusion of the integral order into the local algebra. -/
noncomputable def Calderon64Target.intoLocalAlgebra (p : ℕ) [Fact p.Prime] (T N : ℤ) :
    Calderon64Target.order p T N →+* Calderon64Target.localAlgebra p T N :=
  (Calderon64Target.coeCoordinates p T N).comp
    (Calderon64Target.rootToCoordinates (T : ℤ_[p]) (N : ℤ_[p])).toRingHom

/-- The positive-grid denominator and zero-based numerator of (6.2).
The inverse in the local field is the conjugate scaled by the inverse norm. -/
noncomputable def Calderon64Target.rectangularRatio (p : ℕ) [Fact p.Prime] (T N : ℤ)
    (A B C D : ℕ) : Calderon64Target.localAlgebra p T N :=
  let K := Calderon64Target.localAlgebra p T N
  let numerator := ∏ z : Fin C × Fin D,
    ((A : K) + (B : K) * QuadraticAlgebra.omega -
      ((z.1.val : K) + (z.2.val : K) * QuadraticAlgebra.omega))
  let denominator := ∏ z : Fin C × Fin D,
    (((z.1.val + 1 : ℕ) : K) + ((z.2.val + 1 : ℕ) : K) * QuadraticAlgebra.omega)
  numerator * ((QuadraticAlgebra.norm denominator)⁻¹ • star denominator)

/-- The topology induced by the p-adic topologies of the two integral coordinates. -/
noncomputable def Calderon64Target.orderTopology (p : ℕ) [Fact p.Prime] (T N : ℤ) :
    TopologicalSpace (Calderon64Target.order p T N) :=
  TopologicalSpace.induced (fun x =>
    let z := Calderon64Target.rootToCoordinates (T : ℤ_[p]) (N : ℤ_[p]) x
    (z.re, z.im)) inferInstance

/-- Kevin Calderon, arXiv:2608.00347v1, Conjecture 6.4. -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T N : ℤ), Calderon64Target.admissible p T N →
    ∀ A B C D : ℕ, 1 ≤ C → 1 ≤ D → C ≤ A → D ≤ B →
      let ratio := fun k : ℕ =>
        Calderon64Target.rectangularRatio p T N (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
      (∀ k : ℕ, 1 ≤ k → ∃ w : Calderon64Target.order p T N,
        ratio k - ratio (k - 1) =
          Calderon64Target.intoLocalAlgebra p T N ((p : Calderon64Target.order p T N) ^ (3 * k) * w)) ∧
      (∃ (f : ℕ → Calderon64Target.order p T N) (l : Calderon64Target.order p T N),
        (∀ k, ratio k = Calderon64Target.intoLocalAlgebra p T N (f k)) ∧
          @Tendsto _ _ f atTop (@nhds _ (Calderon64Target.orderTopology p T N) l))
