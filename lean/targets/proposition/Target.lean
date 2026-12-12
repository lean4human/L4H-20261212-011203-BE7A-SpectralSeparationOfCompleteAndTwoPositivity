import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def wishpool_target_prop : Prop :=
  ∃ d : ℕ, 0 < d ∧
    let M := Matrix (Fin d) (Fin d) ℂ
    let operatorExp (L : M →ₗ[ℂ] M) (t : ℝ) : M →ₗ[ℂ] M :=
      letI : NormedRing (M →L[ℂ] M) := ContinuousLinearMap.toNormedRing
      (NormedSpace.exp (t • L.toContinuousLinearMap)).toLinearMap
    let amplify (k : ℕ) (Φ : M →ₗ[ℂ] M) :
        Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ →ₗ[ℂ]
          Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ :=
      let basis := Module.Basis.tensorProduct (Matrix.stdBasis ℂ (Fin k) (Fin k))
        (Matrix.stdBasis ℂ (Fin d) (Fin d))
      let coeffs := LinearMap.toMatrix basis basis
        (TensorProduct.map
          (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) Φ)
      let reindex := Equiv.prodProdProdComm (Fin k) (Fin k) (Fin d) (Fin d)
      let matrixBasis := Matrix.stdBasis ℂ (Fin k × Fin d) (Fin k × Fin d)
      Matrix.toLin matrixBasis matrixBasis (Matrix.reindex reindex reindex coeffs)
    let tracePreserving (L : M →ₗ[ℂ] M) : Prop :=
      ∀ (t : ℝ), 0 ≤ t → ∀ X : M, Matrix.trace (operatorExp L t X) = Matrix.trace X
    let semigroupPositive (k : ℕ) (L : M →ₗ[ℂ] M) : Prop :=
      ∀ (t : ℝ), 0 ≤ t → ∀ X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ,
        X.PosSemidef → (amplify k (operatorExp L t) X).PosSemidef
    ∃ L : M →ₗ[ℂ] M,
      tracePreserving L ∧ semigroupPositive 2 L ∧
        ∀ K : M →ₗ[ℂ] M,
          tracePreserving K → (∀ k : ℕ, 0 < k → semigroupPositive k K) →
            K.charpoly ≠ L.charpoly
