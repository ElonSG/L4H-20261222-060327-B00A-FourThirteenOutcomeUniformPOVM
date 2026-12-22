import Target
import Fourier
import Extremality

open scoped BigOperators Matrix ComplexOrder

lemma freq_unique : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
    agFrequency i j = agFrequency k l → i = k ∧ j = l := by decide

lemma alice_formula (a i j : Fin 4) : agAlice a i j = if a = i ∧ a = j then 1 else 0 := by
  unfold agAlice agRank agBasis
  by_cases h₁ : a = i <;> by_cases h₂ : a = j <;> simp [h₁,h₂]

lemma alice_measurement : agMeasurement agAlice := by
  constructor
  · intro a
    exact ag_rank_psd 1 (agBasis a) (by norm_num)
  · ext i j
    simp only [Matrix.sum_apply, alice_formula]
    by_cases h : i = j
    · subst j
      simp
    · have hz (a : Fin 4) : ¬ (a = i ∧ a = j) := by intro h'; exact h (h'.1.symm.trans h'.2)
      simp [hz, h]

lemma alice_independent : LinearIndependent ℂ agAlice := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h := congrArg (fun X : AGMat => X a a) hc
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, alice_formula] at h
  exact h

lemma alice_symmetric_eq : agAliceSymmetric = agAlice := by
  funext a i j
  unfold agAliceSymmetric agAlice agRank agBasis
  by_cases h₁ : a = i <;> by_cases h₂ : a = j <;> simp [h₁,h₂]

lemma bob_measurement : agMeasurement agBob :=
  ⟨fun a => ag_rank_psd (4/13) (agVector a) (by norm_num), ag_effect_normalized⟩

lemma bob_rank (a : Fin 13) : agBob a = agRank (1/13) (fun i => agRoot ^ (a.val * agExponent i)) := by
  ext i j
  unfold agBob agRank agVector
  rw [star_div₀]
  push_cast
  norm_num
  ring

lemma alice_extremal : agExtremal agAlice := by
  apply ag_extremal_of_independent agAlice alice_measurement alice_independent
  intro a
  exact ⟨1, agBasis a, a, by norm_num, by simp [agBasis], rfl⟩

lemma bob_extremal : agExtremal agBob := by
  apply ag_extremal_of_independent agBob bob_measurement ag_effect_independent
  intro a
  exact ⟨1/13, fun i => agRoot ^ (a.val * agExponent i), 0, by norm_num,
    by norm_num [agExponent], bob_rank a⟩

lemma joint_uniform (a : Fin 4) (b : Fin 13) : agJoint a b = 1/52 := by
  unfold agJoint Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply, alice_formula]
  have h (i : Fin 4) :
      (∑ j : Fin 4, (if a = i ∧ a = j then (1 : ℂ) else 0) * agBob b i j) =
        if a = i then agBob b i i else 0 := by
    by_cases hi : a = i
    · subst i
      simp
    · simp [hi]
  simp_rw [h]
  simp [effect_formula, (freq_zero_iff a a).2 rfl]
  norm_num

lemma entropy_uniform : -Real.log (1 / 52) / Real.log 2 = 2 + Real.log 13 / Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, neg_neg,
    show (52 : ℝ) = 4 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

theorem wishpool_solution : wishpool_target_prop :=
  ⟨freq_zero_iff, freq_surj, freq_unique, ag_vector_norm, alice_measurement, bob_measurement,
    alice_independent, ag_effect_independent, alice_extremal, bob_extremal,
    alice_symmetric_eq.symm ▸ alice_independent, ag_symmetric_dependent, joint_uniform, entropy_uniform⟩
