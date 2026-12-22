import Mathlib

open scoped BigOperators Matrix ComplexOrder

abbrev AGMat := Matrix (Fin 4) (Fin 4) ℂ

def agExponent (i : Fin 4) : ℕ := ![0, 1, 3, 9] i

def agFrequency (i j : Fin 4) : ℕ := (agExponent i + 12 * agExponent j) % 13

noncomputable def agRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 13)

noncomputable def agVector (b : Fin 13) (i : Fin 4) : ℂ :=
  agRoot ^ (b.val * agExponent i) / 2

def agBasis (a i : Fin 4) : ℂ := if a = i then 1 else 0

noncomputable def agRank (s : ℝ) (v : Fin 4 → ℂ) : AGMat :=
  fun i j => (s : ℂ) * v i * star (v j)

noncomputable def agAlice (a : Fin 4) : AGMat := agRank 1 (agBasis a)

noncomputable def agBob (b : Fin 13) : AGMat := agRank (4 / 13) (agVector b)

noncomputable def agAliceSymmetric (a : Fin 4) : AGMat :=
  fun i j => agBasis a i * agBasis a j

noncomputable def agBobSymmetric (b : Fin 13) : AGMat :=
  fun i j => (4 / 13 : ℂ) * agVector b i * agVector b j

def agMeasurement {m : ℕ} (E : Fin m → AGMat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

def agExtremal {m : ℕ} (E : Fin m → AGMat) : Prop :=
  ∀ A B : Fin m → AGMat, agMeasurement A → agMeasurement B →
    (∀ a, A a + B a = (2 : ℂ) • E a) → A = E ∧ B = E

noncomputable def agJoint (a : Fin 4) (b : Fin 13) : ℂ :=
  (1 / 4 : ℂ) * (agAlice a * (agBob b).transpose).trace

def wishpool_target_prop : Prop :=
  (∀ i j, agFrequency i j = 0 ↔ i = j) ∧
  (∀ d : Fin 13, ∃ i j : Fin 4, agFrequency i j = d.val) ∧
  (∀ i j k l, i ≠ j → k ≠ l → agFrequency i j = agFrequency k l → i = k ∧ j = l) ∧
  (∀ b, ∑ i, Complex.normSq (agVector b i) = 1) ∧
  agMeasurement agAlice ∧ agMeasurement agBob ∧
  LinearIndependent ℂ agAlice ∧ LinearIndependent ℂ agBob ∧
  agExtremal agAlice ∧ agExtremal agBob ∧
  LinearIndependent ℂ agAliceSymmetric ∧ ¬ LinearIndependent ℂ agBobSymmetric ∧
  (∀ a b, agJoint a b = 1 / 52) ∧
  -Real.log (1 / 52) / Real.log 2 = 2 + Real.log 13 / Real.log 2
