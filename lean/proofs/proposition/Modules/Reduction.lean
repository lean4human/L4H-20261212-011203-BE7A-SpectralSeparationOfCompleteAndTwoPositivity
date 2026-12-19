import Amp

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace

noncomputable section

namespace SemigroupSpectrum

/-- The trace on the system index, leaving the ancilla index intact. -/
def systemTrace (k d : ℕ) : Joint k d →ₗ[ℂ] Square k where
  toFun X := Matrix.of fun a b => ∑ i : Fin d, X (a, i) (b, i)
  map_add' X Y := by
    ext a b
    simp [Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp [Matrix.smul_apply, Finset.mul_sum]

@[simp] theorem systemTrace_apply {k d : ℕ} (X : Joint k d) (a b : Fin k) :
    systemTrace k d X a b = ∑ i : Fin d, X (a, i) (b, i) := rfl

/-- The trace-preserving four-dimensional reduction map. -/
def R : Square 4 →ₗ[ℂ] Square 4 :=
  (1 / 7 : ℂ) • ((2 : ℂ) •
    (LinearMap.lsmul ℂ (Square 4)).flip (1 : Square 4) ∘ₗ Matrix.traceLinearMap (Fin 4) ℂ ℂ
      - LinearMap.id)

@[simp] theorem R_apply (X : Square 4) (i j : Fin 4) :
    R X i j = (2 * X.trace * (1 : Square 4) i j - X i j) / 7 := by
  simp [R, Matrix.smul_apply, div_eq_mul_inv, mul_assoc, mul_comm]

@[simp] theorem trace_R (X : Square 4) : (R X).trace = X.trace := by
  simp only [R, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.lsmul_apply, traceLinearMap_apply, LinearMap.id_apply,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

private def rankOne {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec v (star v)

/-- Regard a joint vector as a matrix with rows indexed by the ancilla. -/
private def reshape {k d : ℕ} (v : Fin k × Fin d → ℂ) : Matrix (Fin k) (Fin d) ℂ :=
  Matrix.of fun a i => v (a, i)

private theorem systemTrace_rankOne {k d : ℕ} (v : Fin k × Fin d → ℂ) :
    systemTrace k d (rankOne v) = reshape v * (reshape v)ᴴ := by
  ext a b
  simp [rankOne, reshape, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem reshape_kron_mulVec {k d : ℕ} (U : Square k) (v : Fin k × Fin d → ℂ) :
    reshape ((U ⊗ₖ (1 : Square d)) *ᵥ v) = U * reshape v := by
  ext a i
  simp [reshape, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem rankOne_mulVec {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    rankOne (U *ᵥ v) = U * rankOne v * Uᴴ := by
  simp [rankOne, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem absInnerSq_le {ι : Type*} [Fintype ι] (v y : ι → ℂ) :
    Complex.normSq (star v ⬝ᵥ y) ≤
      (∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (y i)) := by
  let v' : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  let y' : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have h := norm_inner_le_norm (𝕜 := ℂ) v' y'
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa [v', y', PiLp.inner_apply, RCLike.inner_apply', dotProduct, mul_comm,
    ← Complex.normSq_eq_norm_sq] using hsq

private theorem absAddSq_le (x y : ℂ) :
    Complex.normSq (x + y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
  have h := Complex.normSq_nonneg (x - y)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at h ⊢
  nlinarith

private theorem rankOne_quadratic {ι : Type*} [Fintype ι] (v y : ι → ℂ) :
    star y ⬝ᵥ (rankOne v *ᵥ y) = (Complex.normSq (star v ⬝ᵥ y) : ℂ) := by
  rw [rankOne, Matrix.vecMulVec_mulVec]
  have h : star y ⬝ᵥ v = star (star v ⬝ᵥ y) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
  rw [dotProduct_smul, h, op_smul_eq_mul, Complex.normSq_eq_conj_mul_self]
  rfl

private theorem diagonal_kron_one {k d : ℕ} (f : Fin k → ℂ) :
    Matrix.diagonal f ⊗ₖ (1 : Square d) =
      Matrix.diagonal (fun ai : Fin k × Fin d => f ai.1) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem diagonal_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (y : ι → ℂ) :
    star y ⬝ᵥ (Matrix.diagonal (fun i => (f i : ℂ)) *ᵥ y) =
      ((∑ i, f i * Complex.normSq (y i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  ring

private theorem gram_diagonal_apply {d : ℕ} (v : Fin 2 × Fin d → ℂ)
    (f : Fin 2 → ℝ)
    (hdiag : reshape v * (reshape v)ᴴ = Matrix.diagonal (fun a => (f a : ℂ)))
    (a : Fin 2) : ∑ i, Complex.normSq (v (a, i)) = f a := by
  have h := congrArg (fun M : Square 2 => (M a a).re) hdiag
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, reshape, Complex.re_sum,
    Complex.mul_re, Complex.normSq_apply, mul_comm] using h

private theorem rankOne_diagonal_domination {d : ℕ} (v : Fin 2 × Fin d → ℂ)
    (f : Fin 2 → ℝ)
    (hdiag : reshape v * (reshape v)ᴴ = Matrix.diagonal (fun a => (f a : ℂ))) :
    ((2 : ℂ) • ((reshape v * (reshape v)ᴴ) ⊗ₖ (1 : Square d)) - rankOne v).PosSemidef := by
  rw [hdiag, diagonal_kron_one]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hd : (Matrix.diagonal (fun ai : Fin 2 × Fin d => (f ai.1 : ℂ))).IsHermitian := by
      apply Matrix.isHermitian_diagonal_of_self_adjoint
      ext ai
      exact Complex.conj_ofReal _
    have hs : IsSelfAdjoint (2 : ℂ) := by simp [IsSelfAdjoint]
    exact (hs.smul hd).sub (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
  intro y
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    diagonal_quadratic, rankOne_quadratic]
  simp only [smul_eq_mul]
  rw [show (2 : ℂ) = ↑(2 : ℝ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply Complex.zero_le_real.mpr
  rw [sub_nonneg]
  have hrow (a : Fin 2) :
      Complex.normSq (star (fun i : Fin d => v (a, i)) ⬝ᵥ (fun i => y (a, i))) ≤
        f a * ∑ i, Complex.normSq (y (a, i)) := by
    rw [← gram_diagonal_apply v f hdiag a]
    exact absInnerSq_le _ _
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [← Finset.mul_sum]
  exact (absAddSq_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (hrow 0) (hrow 1)) (by norm_num))

private theorem rankOne_domination {d : ℕ} (v : Fin 2 × Fin d → ℂ) :
    ((2 : ℂ) • (systemTrace 2 d (rankOne v) ⊗ₖ (1 : Square d)) - rankOne v).PosSemidef := by
  let G : Square 2 := reshape v * (reshape v)ᴴ
  have hG : G.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose (reshape v)).isHermitian
  let U : Square 2 := hG.eigenvectorUnitary
  let W : Joint 2 d := U ⊗ₖ (1 : Square d)
  let w := Wᴴ *ᵥ v
  have hW : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, mul_one]
    rw [show U * Uᴴ = 1 from Unitary.coe_mul_star_self hG.eigenvectorUnitary,
      Matrix.one_kronecker_one]
  have hWv : W *ᵥ w = v := by
    rw [show w = Wᴴ *ᵥ v from rfl, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hw : reshape w = Uᴴ * reshape v := by
    simp [w, W, Matrix.conjTranspose_kronecker, reshape_kron_mulVec]
  have hdiag : reshape w * (reshape w)ᴴ =
      Matrix.diagonal (fun a => (hG.eigenvalues a : ℂ)) := by
    rw [hw, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, U, G,
      Matrix.mul_assoc, RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  have hback : U * (reshape w * (reshape w)ᴴ) * Uᴴ = G := by
    have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    rw [hw, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      U * (Uᴴ * reshape v * ((reshape v)ᴴ * U)) * Uᴴ =
          (U * Uᴴ) * G * (U * Uᴴ) := by simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hu, one_mul, mul_one]
  have hgram : W * ((reshape w * (reshape w)ᴴ) ⊗ₖ (1 : Square d)) * Wᴴ =
      G ⊗ₖ (1 : Square d) := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, mul_one, hback]
  have hproj : W * rankOne w * Wᴴ = rankOne v := by
    rw [← rankOne_mulVec, hWv]
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hgram,
    hproj, systemTrace_rankOne, G] using
    (rankOne_diagonal_domination w _ hdiag).mul_mul_conjTranspose_same W

private def domination (d : ℕ) : Joint 2 d →ₗ[ℂ] Joint 2 d where
  toFun X := (2 : ℂ) • (systemTrace 2 d X ⊗ₖ (1 : Square d)) - X
  map_add' X Y := by
    simp only [map_add, Matrix.add_kronecker, smul_add]
    abel
  map_smul' c X := by
    simp only [map_smul, Matrix.smul_kronecker, RingHom.id_apply, smul_sub]
    rw [smul_comm (2 : ℂ) c]

/-- The two-dimensional ancilla reduction inequality. -/
theorem systemTrace_domination {d : ℕ} {X : Joint 2 d} (hX : X.PosSemidef) :
    ((2 : ℂ) • (systemTrace 2 d X ⊗ₖ (1 : Square d)) - X).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  let A := (star B : Joint 2 d)
  let v (i : Fin 2 × Fin d) : Fin 2 × Fin d → ℂ := fun j => A j i
  have hsum : X = ∑ i, rankOne (v i) := by
    have hA : Aᴴ = B := by simp [A, Matrix.star_eq_conjTranspose]
    rw [hB, ← show A * Aᴴ = star B * B by rw [hA]]
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOne, v, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  change (domination d X).PosSemidef
  rw [hsum, map_sum]
  exact Matrix.posSemidef_sum _ fun i _ => rankOne_domination (v i)

theorem amplify_R_apply (X : Joint 2 4) :
    amplify 2 R X = (1 / 7 : ℂ) • ((2 : ℂ) • (systemTrace 2 4 X ⊗ₖ (1 : Square 4)) - X) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [Matrix.trace, Matrix.kroneckerMap_apply, Matrix.smul_apply, div_eq_mul_inv,
    mul_comm]
  ring

theorem amplifiedPositive_R : AmplifiedPositive 2 R := by
  intro X hX
  rw [amplify_R_apply]
  exact (systemTrace_domination hX).smul (by norm_num [Complex.nonneg_iff])

end SemigroupSpectrum
