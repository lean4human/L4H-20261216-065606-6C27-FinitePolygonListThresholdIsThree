import Mathlib.Order.Hom.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

abbrev Pt778 (d : ℕ) := Fin d → ℝ

noncomputable def dim778 {d : ℕ} (S : Finset (Pt778 d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (S : Set (Pt778 d)))

def supporting778 {d : ℕ} (S T : Finset (Pt778 d)) : Prop :=
  T.Nonempty ∧ ∃ L : Pt778 d →ₗ[ℝ] ℝ, ∃ a : ℝ,
    (∀ x ∈ S, L x ≤ a) ∧ ∀ x ∈ S, (x ∈ T ↔ L x = a)

noncomputable def faces778 {d : ℕ} (S : Finset (Pt778 d)) (k : ℕ) :
    Finset (Finset (Pt778 d)) := by
  classical
  exact S.powerset.filter fun T => supporting778 S T ∧ dim778 T = k

abbrev Lattice778 {d : ℕ} (S : Finset (Pt778 d)) :=
  {T : Finset (Pt778 d) // T ⊆ S ∧ (T = ∅ ∨ supporting778 S T)}

def same778 {d e : ℕ} (S : Finset (Pt778 d)) (T : Finset (Pt778 e)) : Prop :=
  Nonempty (Lattice778 S ≃o Lattice778 T)

def listBound778 (k D : ℕ) : Prop :=
  ∃ L : Finset (Finset (Pt778 k)), (∀ U ∈ L, U.Nonempty ∧ dim778 U = k) ∧
    ∀ d : ℕ, D ≤ d → ∀ S : Finset (Pt778 d), S.Nonempty → dim778 S = d →
      ∃ T ∈ faces778 S k, ∃ U ∈ L, same778 T U

def wishpool_target_prop : Prop :=
  listBound778 2 3 ∧ ¬ listBound778 2 2