import Mathlib

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder

/-- A computational basis word has one bit for each ion. -/
abbrev PauliFisher.Word (n : ℕ) := Fin n → Fin 2

abbrev PauliFisher.Operator (n : ℕ) := Matrix (PauliFisher.Word n) (PauliFisher.Word n) ℂ

/-- The settings `0, 1, 2` represent `X, Y, Z`. Outcomes `0, 1` represent `+1, -1`. -/
noncomputable def PauliFisher.eigenvector (s : Fin 3) (o : Fin 2) : Fin 2 → ℂ :=
  let a : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let sign : ℂ := (-1 : ℂ) ^ (o : ℕ)
  if s = 2 then
    if o = 0 then ![1, 0] else ![0, 1]
  else if s = 0 then ![a, sign * a]
  else ![a, Complex.I * sign * a]

noncomputable def PauliFisher.productVector {n : ℕ} (s : Fin n → Fin 3)
    (o : PauliFisher.Word n) (b : PauliFisher.Word n) : ℂ :=
  ∏ j, PauliFisher.eigenvector (s j) (o j) (b j)

noncomputable def PauliFisher.readout {n : ℕ} (A : PauliFisher.Operator n)
    (u : PauliFisher.Word n → ℂ) : ℝ :=
  (star u ⬝ᵥ (A *ᵥ u)).re

/-- Real division assigns a zero summand to an outcome of zero probability. -/
noncomputable def PauliFisher.settingFisher {n : ℕ} (ρ v : PauliFisher.Operator n)
    (s : Fin n → Fin 3) : ℝ :=
  ∑ o : PauliFisher.Word n, PauliFisher.readout v (PauliFisher.productVector s o) ^ 2 /
    PauliFisher.readout ρ (PauliFisher.productVector s o)

noncomputable def PauliFisher.averageFisher {n : ℕ} (ρ v : PauliFisher.Operator n) : ℝ :=
  Finset.univ.expect (PauliFisher.settingFisher ρ v)

def PauliFisher.IsDensity {n : ℕ} (ρ : PauliFisher.Operator n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A tangent is the derivative at zero of a curve of rank-`r` density matrices. -/
def PauliFisher.IsRankTangent {n : ℕ} (r : ℕ) (ρ v : PauliFisher.Operator n) : Prop :=
  ∃ γ : ℝ → PauliFisher.Operator n,
    γ 0 = ρ ∧ HasDerivAt γ v 0 ∧ ∀ t, PauliFisher.IsDensity (γ t) ∧ (γ t).rank = r

/-- The dimension-independent lower bound for uniformly averaged Pauli Fisher information. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    ∀ ρ v : PauliFisher.Operator n,
      PauliFisher.IsDensity ρ → ρ.rank = r → PauliFisher.IsRankTangent r ρ v →
      c * (v * v).trace.re ≤ PauliFisher.averageFisher ρ v
