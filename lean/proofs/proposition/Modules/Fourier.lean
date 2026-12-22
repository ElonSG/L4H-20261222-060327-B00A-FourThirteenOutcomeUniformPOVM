import Target

open scoped BigOperators Matrix ComplexOrder

lemma ag_primitive : IsPrimitiveRoot agRoot 13 := by
  unfold agRoot
  simpa using Complex.isPrimitiveRoot_exp 13 (by decide)

lemma ag_pow : agRoot ^ 13 = 1 := ag_primitive.pow_eq_one

lemma ag_ne_zero : agRoot ≠ 0 := by
  intro h
  have hp := ag_pow
  simp [h] at hp

lemma ag_star : star agRoot = agRoot ^ 12 := by
  have h := Complex.inv_eq_conj (ag_primitive.norm'_eq_one (by decide))
  change agRoot⁻¹ = star agRoot at h
  rw [← h]
  calc
    agRoot⁻¹ = agRoot⁻¹ * 1 := by simp
    _ = agRoot⁻¹ * agRoot^13 := by rw [ag_pow]
    _ = agRoot^12 := by
      rw [show agRoot^13 = agRoot * agRoot^12 by rw [← pow_succ']]
      rw [← mul_assoc, inv_mul_cancel₀ ag_ne_zero, one_mul]

lemma ag_mod (m : ℕ) : agRoot ^ m = agRoot ^ (m % 13) := by
  conv_lhs => rw [← Nat.mod_add_div m 13]
  rw [pow_add, pow_mul, ag_pow, one_pow, mul_one]

lemma ag_mul_mod (a m : ℕ) : agRoot ^ (a*m) = agRoot ^ (a*(m%13)) := by
  rw [Nat.mul_comm a m, pow_mul, ag_mod m, ← pow_mul, Nat.mul_comm]

lemma fourier_sum (m : ℕ) :
    (∑ a : Fin 13, agRoot^(a.val*m)) = if 13 ∣ m then (13 : ℂ) else 0 := by
  classical
  calc
    (∑ a : Fin 13, agRoot^(a.val*m)) = ∑ a : Fin 13, (agRoot^m)^a.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← pow_mul, Nat.mul_comm]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      by_cases hm : 13 ∣ m
      · rw [(ag_primitive.pow_eq_one_iff_dvd m).2 hm]
        simp [hm]
      · have ne : agRoot^m ≠ 1 := fun h => hm ((ag_primitive.pow_eq_one_iff_dvd m).1 h)
        have hp : (agRoot^m)^13 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, ag_pow, one_pow]
        have e := geom_sum_mul (agRoot^m) 13
        rw [hp, sub_self] at e
        rw [show (if 13 ∣ m then (13 : ℂ) else 0) = 0 by simp [hm]]
        exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)

lemma effect_formula (a : Fin 13) (i j : Fin 4) :
    agBob a i j = agRoot^(a.val*agFrequency i j)/13 := by
  unfold agBob agRank agVector agFrequency
  rw [star_div₀, star_pow, ag_star]
  norm_num
  rw [← pow_mul]
  have h : agRoot^(a.val*agExponent i)*agRoot^((a.val*agExponent j)*12) =
      agRoot^(a.val*(agExponent i+12*agExponent j)) := by
    rw [← pow_add]
    congr 1
    ring
  rw [← ag_mul_mod a.val (agExponent i+12*agExponent j)]
  linear_combination (1/13 : ℂ) * h

lemma symmetric_formula (a : Fin 13) (i j : Fin 4) :
    agBobSymmetric a i j = agRoot^(a.val*(agExponent i+agExponent j))/13 := by
  unfold agBobSymmetric agVector
  rw [Nat.mul_add, pow_add]
  ring

lemma freq_zero_iff (i j : Fin 4) : agFrequency i j = 0 ↔ i=j := by
  fin_cases i <;> fin_cases j <;> decide

lemma freq_lt (i j : Fin 4) : agFrequency i j < 13 := Nat.mod_lt _ (by decide)

lemma freq_surj (m : Fin 13) : ∃ i j : Fin 4, agFrequency i j = m.val := by
  fin_cases m <;> decide

lemma ag_vector_norm (a : Fin 13) : ∑ i, Complex.normSq (agVector a i) = 1 := by
  have hr (i : Fin 4) : Complex.normSq (agVector a i) = 1/4 := by
    rw [Complex.normSq_eq_norm_sq, agVector, norm_div, norm_pow,
      ag_primitive.norm'_eq_one (by decide)]
    norm_num
  simp [hr]

lemma ag_effect_normalized : ∑ a, agBob a = 1 := by
  classical
  ext i j
  simp only [Matrix.sum_apply, effect_formula, ← Finset.sum_div, fourier_sum]
  by_cases h : i=j
  · rw [(freq_zero_iff i j).2 h]
    simp [h, Matrix.one_apply]
  · have hn : ¬ 13 ∣ agFrequency i j := by
      have hl := freq_lt i j
      have hne := mt (freq_zero_iff i j).1 h
      omega
    simp [hn, h]

lemma ag_symmetric_dependent : ¬ LinearIndependent ℂ agBobSymmetric := by
  classical
  intro h
  let c : Fin 13 → ℂ := fun a => agRoot^(a.val*6)
  have hc : ∑ a, c a • agBobSymmetric a = 0 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symmetric_formula, Matrix.zero_apply, c]
    have e (a : Fin 13) : agRoot^(a.val*6)*(agRoot^(a.val*(agExponent i+agExponent j))/13) =
      agRoot^(a.val*(6+agExponent i+agExponent j))/13 := by
      rw [← mul_div_assoc, ← pow_add]
      congr 2
      ring
    simp_rw [e, ← Finset.sum_div, fourier_sum]
    have hn : ¬ 13 ∣ (6+agExponent i+agExponent j) := by
      fin_cases i <;> fin_cases j <;> decide
    simp [hn]
  have q := Fintype.linearIndependent_iff.mp h c hc 0
  norm_num [c] at q

lemma fourier_injective (c : Fin 13 → ℂ)
    (hc : ∀ m : Fin 13, ∑ b : Fin 13, c b * agRoot^(b.val*m.val) = 0) :
    ∀ a, c a = 0 := by
  classical
  intro a
  have hz : (∑ m : Fin 13, agRoot^(m.val*(13-a.val)) *
      (∑ b : Fin 13, c b * agRoot^(b.val*m.val))) = 0 := by simp [hc]
  have heq : (∑ m : Fin 13, agRoot^(m.val*(13-a.val)) *
      (∑ b : Fin 13, c b * agRoot^(b.val*m.val))) =
      ∑ b : Fin 13, c b * (∑ m : Fin 13, agRoot^(m.val*(b.val+13-a.val))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m _
    calc
      agRoot^(m.val*(13-a.val))*(c b*agRoot^(b.val*m.val)) =
          c b*(agRoot^(m.val*(13-a.val))*agRoot^(b.val*m.val)) := by ring
      _ = _ := by
        rw [← pow_add]
        congr 2
        rw [Nat.mul_comm b.val m.val, ← Nat.mul_add]
        congr 1
        omega
  rw [heq] at hz
  simp_rw [fourier_sum] at hz
  have hsingle : (∑ b : Fin 13, c b * (if 13 ∣ b.val+13-a.val then (13:ℂ) else 0)) = c a * 13 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have ne : b.val ≠ a.val := fun h => hba (Fin.ext h)
      have hn : ¬ 13 ∣ b.val+13-a.val := by omega
      simp [hn]
    · simp
  rw [hsingle] at hz
  exact (mul_eq_zero.mp hz).resolve_right (by norm_num)

lemma ag_effect_independent : LinearIndependent ℂ agBob := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply fourier_injective c
  intro m
  obtain ⟨i,j,hij⟩ := freq_surj m
  have q := congrArg (fun M : AGMat => M i j) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, effect_formula, hij, Matrix.zero_apply] at q
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at q
  exact (div_eq_zero_iff.mp q).resolve_right (by norm_num)
