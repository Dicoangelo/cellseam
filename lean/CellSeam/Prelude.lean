import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# CellSeam Prelude

Selective Mathlib v4.12.0 imports and compositional proof-carrying certificate
combinators for formal-to-biological perturbation seams (ZERO `sorry`, ZERO
custom axioms: strictly `{propext, Quot.sound, Classical.choice}`).
-/

namespace CellSeam

/-- A formally verified biological/geometric modeling law over perturbation context `P`. -/
structure BiologicalLaw (P : Type*) where
  admissible : P → Prop
  property : P → Prop
  sound : ∀ p : P, admissible p → property p

/-- An epistemic seam obstruction certificate separating safe evidenced regimes
    from nullspace/uncalibrated failure regimes. -/
structure SeamObstruction (P : Type*) where
  safeRegime : P → Prop
  certifiedProperty : P → Prop
  seamFailure : P → Prop
  safe_sound : ∀ p : P, safeRegime p → certifiedProperty p
  obstructs : ∀ p : P, ¬ safeRegime p → seamFailure p

/-- Zero-search composition of a base biological law with a verified seam obstruction. -/
structure CertifiedPerturbationModel (P : Type*) where
  refinedDomain : P → Prop
  baseProperty : P → Prop
  seamSafeProperty : P → Prop
  sound : ∀ p : P, refinedDomain p → baseProperty p ∧ seamSafeProperty p

def composeLawAndSeam {P : Type*}
    (law : BiologicalLaw P)
    (obs : SeamObstruction P) : CertifiedPerturbationModel P where
  refinedDomain := fun p => law.admissible p ∧ obs.safeRegime p
  baseProperty := law.property
  seamSafeProperty := obs.certifiedProperty
  sound := fun p ⟨ha, hs⟩ => ⟨law.sound p ha, obs.safe_sound p hs⟩

lemma real_div_le_one_of_le {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) : a / b ≤ 1 := by
  rw [div_le_one hb]
  exact hab

lemma real_div_nonneg_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  exact div_nonneg ha (le_of_lt hb)

end CellSeam
