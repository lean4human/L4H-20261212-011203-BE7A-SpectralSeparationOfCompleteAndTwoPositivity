import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

noncomputable section

namespace SemigroupSpectrum

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Joint (k d : ℕ) := Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ

/-- The amplification in the fixed WishPool target. -/
def amplify {d : ℕ} (k : ℕ) (Φ : Square d →ₗ[ℂ] Square d) :
    Joint k d →ₗ[ℂ] Joint k d :=
  let basis := Module.Basis.tensorProduct (Matrix.stdBasis ℂ (Fin k) (Fin k))
    (Matrix.stdBasis ℂ (Fin d) (Fin d))
  let coeffs := LinearMap.toMatrix basis basis
    (TensorProduct.map (LinearMap.id : Square k →ₗ[ℂ] Square k) Φ)
  let reindex := Equiv.prodProdProdComm (Fin k) (Fin k) (Fin d) (Fin d)
  let matrixBasis := Matrix.stdBasis ℂ (Fin k × Fin d) (Fin k × Fin d)
  Matrix.toLin matrixBasis matrixBasis (Matrix.reindex reindex reindex coeffs)

/-- The system block in the given ancilla row and column. -/
def block {k d : ℕ} (X : Joint k d) (a b : Fin k) : Square d :=
  X.submatrix (Prod.mk a) (Prod.mk b)

@[simp] theorem block_apply {k d : ℕ} (X : Joint k d) (a b : Fin k) (i j : Fin d) :
    block X a b i j = X (a, i) (b, j) := rfl

private def blockAmplify {d : ℕ} (k : ℕ) (Φ : Square d →ₗ[ℂ] Square d) :
    Joint k d →ₗ[ℂ] Joint k d where
  toFun X := Matrix.of fun ai bj => Φ (block X ai.1 bj.1) ai.2 bj.2
  map_add' X Y := by
    ext ai bj
    change Φ (block (X + Y) ai.1 bj.1) ai.2 bj.2 = _
    rw [show block (X + Y) ai.1 bj.1 = block X ai.1 bj.1 + block Y ai.1 bj.1 from rfl,
      map_add]
    rfl
  map_smul' c X := by
    ext ai bj
    change Φ (block (c • X) ai.1 bj.1) ai.2 bj.2 = _
    rw [show block (c • X) ai.1 bj.1 = c • block X ai.1 bj.1 from rfl, map_smul]
    rfl

private theorem stdBasis_repr_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℂ) (i : m) (j : n) :
    (Matrix.stdBasis ℂ m n).repr X (i, j) = X i j := by
  conv_rhs => rw [← (Matrix.stdBasis ℂ m n).sum_repr X]
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single (i, j)]
  · rw [Matrix.smul_apply, Matrix.stdBasis_eq_single]
    simp
  · rintro ⟨i', j'⟩ _ h
    rw [Matrix.smul_apply, Matrix.stdBasis_eq_single]
    have h' : ¬(i = i' ∧ j = j') := by
      simpa [Prod.mk.injEq, eq_comm] using h
    simp [h', eq_comm]
  · simp

private theorem block_single {k d : ℕ} (a b c e : Fin k) (i j : Fin d) :
    block (Matrix.single (c, i) (e, j) (1 : ℂ)) a b =
      if (a, b) = (c, e) then Matrix.single i j 1 else 0 := by
  by_cases h : (a, b) = (c, e)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    ext r s
    simp [Matrix.single_apply]
  · have h' : ¬(a = c ∧ b = e) := by simpa only [Prod.mk.injEq] using h
    ext r s
    simp only [h, ↓reduceIte, block_apply, Matrix.zero_apply, Matrix.single_apply]
    split_ifs with h''
    · exact (h' ⟨(congrArg Prod.fst h''.1).symm, (congrArg Prod.fst h''.2).symm⟩).elim
    · rfl

private theorem amplify_eq_blockAmplify {d : ℕ} (k : ℕ) (Φ : Square d →ₗ[ℂ] Square d) :
    amplify k Φ = blockAmplify k Φ := by
  apply (LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin k × Fin d) (Fin k × Fin d))
    (Matrix.stdBasis ℂ (Fin k × Fin d) (Fin k × Fin d))).injective
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, r⟩, ⟨e, s⟩⟩
  rw [amplify, LinearMap.toMatrix_toLin, TensorProduct.toMatrix_map,
    LinearMap.toMatrix_id]
  change ((1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) ⊗ₖ
      LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin d) (Fin d))
        (Matrix.stdBasis ℂ (Fin d) (Fin d)) Φ) ((a, b), (i, j)) ((c, e), (r, s)) =
    (LinearMap.toMatrix _ _ (blockAmplify k Φ)) ((a, i), (b, j)) ((c, r), (e, s))
  simp only [Matrix.kroneckerMap_apply, LinearMap.toMatrix_apply, stdBasis_repr_apply,
    Matrix.stdBasis_eq_single, Matrix.one_apply]
  change (if (a, b) = (c, e) then 1 else 0) * Φ (Matrix.single r s 1) i j =
    Φ (block (Matrix.single (c, r) (e, s) 1) a b) i j
  rw [block_single]
  split_ifs <;> simp

@[simp] theorem amplify_apply {k d : ℕ} (Φ : Square d →ₗ[ℂ] Square d)
    (X : Joint k d) (a b : Fin k) (i j : Fin d) :
    amplify k Φ X (a, i) (b, j) = Φ (block X a b) i j := by
  rw [amplify_eq_blockAmplify]
  rfl

@[simp] theorem block_amplify {k d : ℕ} (Φ : Square d →ₗ[ℂ] Square d)
    (X : Joint k d) (a b : Fin k) :
    block (amplify k Φ X) a b = Φ (block X a b) := by
  ext i j
  simp

@[simp] theorem amplify_id (k d : ℕ) :
    amplify k (LinearMap.id : Square d →ₗ[ℂ] Square d) = LinearMap.id := by
  ext X ⟨a, i⟩ ⟨b, j⟩
  simp

@[simp] theorem amplify_comp {d : ℕ} (k : ℕ) (Φ Ψ : Square d →ₗ[ℂ] Square d) :
    amplify k (Φ.comp Ψ) = (amplify k Φ).comp (amplify k Ψ) := by
  ext X ⟨a, i⟩ ⟨b, j⟩
  simp

/-- Amplification as a linear operator on linear maps. -/
def amplifyLinear {d : ℕ} (k : ℕ) :
    (Square d →ₗ[ℂ] Square d) →ₗ[ℂ] (Joint k d →ₗ[ℂ] Joint k d) where
  toFun := amplify k
  map_add' Φ Ψ := by
    ext X ⟨a, i⟩ ⟨b, j⟩
    simp
  map_smul' c Φ := by
    ext X ⟨a, i⟩ ⟨b, j⟩
    simp

/-- The closed cone of maps that are positive after amplification. -/
def AmplifiedPositive {d : ℕ} (k : ℕ) (Φ : Square d →ₗ[ℂ] Square d) : Prop :=
  ∀ X : Joint k d, X.PosSemidef → (amplify k Φ X).PosSemidef

/-- Amplification is continuous for the operator norm on endomorphisms. -/
def amplifyCLM {d : ℕ} (k : ℕ) :
    (Square d →L[ℂ] Square d) →L[ℂ] (Joint k d →L[ℂ] Joint k d) :=
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    amplifyLinear k ∘ₗ LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem amplifyCLM_apply {k d : ℕ} (Φ : Square d →L[ℂ] Square d)
    (X : Joint k d) :
    amplifyCLM k Φ X = amplify k Φ.toLinearMap X := rfl

theorem isClosed_amplifiedPositive {d : ℕ} (k : ℕ) :
    IsClosed {Φ : Square d →L[ℂ] Square d | AmplifiedPositive k Φ.toLinearMap} := by
  have hset : {Φ : Square d →L[ℂ] Square d | AmplifiedPositive k Φ.toLinearMap} =
      ⋂ X : {X : Joint k d // X.PosSemidef},
        (fun Φ => amplifyCLM k Φ X.1) ⁻¹' {A : Joint k d | A.PosSemidef} := by
    ext Φ
    simp [AmplifiedPositive, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun X => Matrix.posSemidef_is_closed.preimage (by fun_prop)

theorem amplifiedPositive_id (k d : ℕ) :
    AmplifiedPositive k (LinearMap.id : Square d →ₗ[ℂ] Square d) := by
  intro X hX
  simpa using hX

theorem AmplifiedPositive.comp {k d : ℕ} {Φ Ψ : Square d →ₗ[ℂ] Square d}
    (hΦ : AmplifiedPositive k Φ) (hΨ : AmplifiedPositive k Ψ) :
    AmplifiedPositive k (Φ.comp Ψ) := by
  intro X hX
  simpa using hΦ _ (hΨ X hX)

theorem AmplifiedPositive.add {k d : ℕ} {Φ Ψ : Square d →ₗ[ℂ] Square d}
    (hΦ : AmplifiedPositive k Φ) (hΨ : AmplifiedPositive k Ψ) :
    AmplifiedPositive k (Φ + Ψ) := by
  intro X hX
  change (amplifyLinear k (Φ + Ψ) X).PosSemidef
  rw [map_add]
  exact (hΦ X hX).add (hΨ X hX)

theorem AmplifiedPositive.smul {k d : ℕ} {Φ : Square d →ₗ[ℂ] Square d}
    (hΦ : AmplifiedPositive k Φ) {c : ℂ} (hc : 0 ≤ c) :
    AmplifiedPositive k (c • Φ) := by
  intro X hX
  change (amplifyLinear k (c • Φ) X).PosSemidef
  rw [map_smul]
  exact (hΦ X hX).smul hc

end SemigroupSpectrum
