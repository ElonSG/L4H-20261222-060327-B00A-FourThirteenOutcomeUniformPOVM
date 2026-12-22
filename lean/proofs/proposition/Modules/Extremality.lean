import Target

open scoped BigOperators Matrix ComplexOrder

lemma ag_rank_psd (s : ℝ) (v : Fin 4 → ℂ) (hs : 0 ≤ s) : (agRank s v).PosSemidef := by
  have h := (Matrix.posSemidef_vecMulVec_self_star v).smul hs
  convert h using 1
  ext i j
  change (s : ℂ) * v i * star (v j) = (s : ℂ) * (v i * star (v j))
  ring

lemma ag_rank_summand (s : ℝ) (v : Fin 4 → ℂ) (p : Fin 4) (hv : v p = 1)
    (hs : s ≠ 0) (A B : AGMat) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A + B = (2 : ℂ) • agRank s v) : ∃ c : ℂ, A = c • agRank s v := by
  classical
  have hcol (j : Fin 4) : ∀ i : Fin 4, A i j = star (v j) * A i p := by
    let x : Fin 4 → ℂ := Pi.single j 1 - (star (v j)) • Pi.single p 1
    have haction (M : AGMat) (i : Fin 4) : (M *ᵥ x) i = M i j - star (v j) * M i p := by
      simp [x, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.col, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
    have hzero : agRank s v *ᵥ x = 0 := by
      ext i
      rw [haction]
      simp [agRank, hv]
      ring
    have hsum : A *ᵥ x + B *ᵥ x = 0 := by
      rw [← Matrix.add_mulVec, hAB, Matrix.smul_mulVec, hzero, smul_zero]
    have hquad : star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) = 0 := by
      rw [← dotProduct_add, hsum]
      simp
    have hquadA : star x ⬝ᵥ (A *ᵥ x) = 0 := by
      apply le_antisymm _ (hA.dotProduct_mulVec_nonneg x)
      rw [add_comm] at hquad
      exact le_of_add_le_of_nonneg_right hquad.le (hB.dotProduct_mulVec_nonneg x)
    have hx := hA.dotProduct_mulVec_zero_iff.mp hquadA
    intro i
    have e := congrFun hx i
    rw [haction] at e
    exact sub_eq_zero.mp e
  have hpcol (i : Fin 4) : A i p = v i * A p p := by
    calc
      A i p = star (A p i) := (hA.isHermitian.apply i p).symm
      _ = _ := by rw [hcol i p]; simp only [star_mul, star_star, hA.isHermitian.apply p p]; ring
  refine ⟨A p p / (s : ℂ), ?_⟩
  ext i j
  rw [hcol j i, hpcol i, Matrix.smul_apply, smul_eq_mul]
  unfold agRank
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp

lemma ag_extremal_of_independent {m : ℕ} (E : Fin m → AGMat) (hE : agMeasurement E)
    (hLI : LinearIndependent ℂ E)
    (hR : ∀ a, ∃ (s : ℝ) (v : Fin 4 → ℂ) (p : Fin 4), s ≠ 0 ∧ v p = 1 ∧ E a = agRank s v) :
    agExtremal E := by
  classical
  intro A B hA hB hAB
  have hpart (A B : Fin m → AGMat) (hA : agMeasurement A) (hB : agMeasurement B)
      (hAB : ∀ a, A a + B a = (2 : ℂ) • E a) : A = E := by
    have hc (a : Fin m) : ∃ c : ℂ, A a = c • E a := by
      obtain ⟨s,v,p,hs,hv,hEq⟩ := hR a
      rw [hEq]
      exact ag_rank_summand s v p hv hs (A a) (B a) (hA.1 a) (hB.1 a) (by rw [← hEq]; exact hAB a)
    choose c hc using hc
    have hsum : (∑ a, (c a - 1) • E a) = 0 := by
      simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib, ← hc]
      rw [hA.2, hE.2, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hLI _ hsum
    funext a
    rw [hc a, sub_eq_zero.mp (hzero a), one_smul]
  exact ⟨hpart A B hA hB hAB, hpart B A hB hA (by intro a; rw [add_comm]; exact hAB a)⟩
