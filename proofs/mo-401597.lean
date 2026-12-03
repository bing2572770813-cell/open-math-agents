import OMAStatements.S_mo_401597

open scoped BigOperators

namespace OMA.Mo401597

open S_mo_401597 Matrix

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

private def slice (T : Tensor4) (s : Fin 3) : M :=
  Matrix.of fun i j => T ![s, i, j, 0]

private theorem diagonalComm (a b c : Fin 3 → ℂ) :
    diagonal a * diagonal b * diagonal c = diagonal c * diagonal b * diagonal a := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  ext i
  ring

private theorem sandwich (U V : M) (a b c : Fin 3 → ℂ) :
    (U * diagonal b * V) * (U * diagonal a * V).adjugate * (U * diagonal c * V) =
      (U * diagonal c * V) * (U * diagonal a * V).adjugate * (U * diagonal b * V) := by
  simp only [adjugate_mul_distrib, adjugate_diagonal]
  let d : Fin 3 → ℂ := fun i => ∏ j ∈ Finset.univ.erase i, a j
  change U * diagonal b * V * (V.adjugate * (diagonal d * U.adjugate)) * (U * diagonal c * V) =
    U * diagonal c * V * (V.adjugate * (diagonal d * U.adjugate)) * (U * diagonal b * V)
  have factor (v w : Fin 3 → ℂ) :
      U * diagonal v * V * (V.adjugate * (diagonal d * U.adjugate)) * (U * diagonal w * V) =
        (V.det * U.det) • (U * (diagonal v * diagonal d * diagonal w) * V) := by
    calc
      _ = U * diagonal v * (V * V.adjugate) * diagonal d * (U.adjugate * U) * diagonal w * V := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [mul_adjugate, adjugate_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc]
        rw [mul_comm U.det V.det]
  rw [factor, factor, diagonalComm]

private theorem pureSlice (u : Fin 3 → Fin 4 → Fin 3 → ℂ) (s : Fin 3) :
    slice (pureSum u) s =
      (Matrix.of fun i k => u k 1 i) * diagonal (fun k => u k 0 s * u k 3 0) *
        (Matrix.of fun k j => u k 2 j) := by
  ext i j
  simp only [slice, pureSum, of_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp; ring

private theorem continuousSlice (s : Fin 3) : Continuous (fun T : Tensor4 => slice T s) := by
  unfold slice
  exact continuous_matrix fun _ _ => continuous_apply _

private theorem outside : exampleTensor ∉ closure (Set.range pureSum) := by
  let C : Set Tensor4 := {T | slice T 1 * (slice T 0).adjugate * slice T 2 =
    slice T 2 * (slice T 0).adjugate * slice T 1}
  have hc : IsClosed C := isClosed_eq
    (((continuousSlice 1).matrix_mul (continuousSlice 0).matrix_adjugate).matrix_mul (continuousSlice 2))
    (((continuousSlice 2).matrix_mul (continuousSlice 0).matrix_adjugate).matrix_mul (continuousSlice 1))
  have hsub : Set.range pureSum ⊆ C := by
    rintro _ ⟨u, rfl⟩
    change slice (pureSum u) 1 * (slice (pureSum u) 0).adjugate * slice (pureSum u) 2 = _
    simp only [pureSlice]
    exact sandwich _ _ _ _ _
  intro h
  have he := (closure_minimal hsub hc) h
  change slice exampleTensor 1 * (slice exampleTensor 0).adjugate * slice exampleTensor 2 =
    slice exampleTensor 2 * (slice exampleTensor 0).adjugate * slice exampleTensor 1 at he
  have h0 : slice exampleTensor 0 = 1 := by ext i j; simp [slice, exampleTensor, threeSlices]
  have h1 : slice exampleTensor 1 = Matrix.single 0 1 1 := by
    ext i j; simp [slice, exampleTensor, threeSlices]
  have h2 : slice exampleTensor 2 = Matrix.single 1 0 1 := by
    ext i j; simp [slice, exampleTensor, threeSlices]
  rw [h0, h1, h2, adjugate_one, Matrix.mul_one, Matrix.mul_one] at he
  have bad := congrArg (fun A : M => A 0 0) he
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single] at bad

private def rowSupport (mask : Fin 4 → Bool) :
    Finset ({i : Fin 4 // mask i = true} → Fin 3) :=
  Finset.univ.filter fun row => ∀ h : mask 3 = true, row ⟨3, h⟩ = 0

private def colSupport (mask : Fin 4 → Bool) :
    Finset ({i : Fin 4 // mask i = false} → Fin 3) :=
  Finset.univ.filter fun col => ∀ h : mask 3 = false, col ⟨3, h⟩ = 0

private theorem countSupport (mask : Fin 4 → Bool) :
    (rowSupport mask).card ≤ 3 ∨ (colSupport mask).card ≤ 3 := by
  fin_cases mask <;> decide

private theorem flattenBound (mask : Fin 4 → Bool) : (flatten exampleTensor mask).rank ≤ 3 := by
  rcases countSupport mask with h | h
  · apply (rank_le_card_of_support_subset _ (rowSupport mask) ?_).trans h
    intro row hr
    change row ∈ rowSupport mask
    simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hh
    by_contra hz
    apply hr
    funext col
    simp [flatten, Matrix.row, exampleTensor, hh, hz]
  · rw [← rank_transpose]
    apply (rank_le_card_of_support_subset _ (colSupport mask) ?_).trans h
    intro col hc
    change col ∈ colSupport mask
    simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hh
    by_contra hz
    apply hc
    funext row
    simp [flatten, Matrix.row, exampleTensor, hh, hz]

end OMA.Mo401597

theorem OMA.solution : type_of% @OMA.S_mo_401597.main :=
  ⟨OMA.Mo401597.flattenBound, OMA.Mo401597.outside⟩
