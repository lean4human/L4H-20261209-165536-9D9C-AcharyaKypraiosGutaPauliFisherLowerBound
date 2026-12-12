-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Tomography.PauliFisherGHZRefutation

open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder
open D5.S3.Quantum.Tomography.PauliFisherGHZRefutation

private theorem pauliFisherEigen_eq (s : Fin 3) (o b : Fin 2) :
    PauliFisher.eigenvector s o b = pauliEigen s o b := by
  fin_cases s <;> rfl

private theorem pauliFisherProduct_eq {n : ℕ} (s : Fin n → Fin 3)
    (o : PauliFisher.Word n) : PauliFisher.productVector s o = productVector s o := by
  funext b
  change (∏ j, PauliFisher.eigenvector (s j) (o j) (b j)) =
    ∏ j, pauliEigen (s j) (o j) (b j)
  simp only [pauliFisherEigen_eq]

private theorem pauliFisherReadout_eq {n : ℕ} (A : PauliFisher.Operator n)
    (u : PauliFisher.Word n → ℂ) :
    PauliFisher.readout A u = D5.S3.Quantum.Recovery.ProductPrefixRigidity.readout A u := by
  rfl

private theorem pauliFisherSetting_eq {n : ℕ} (ρ v : PauliFisher.Operator n)
    (s : Fin n → Fin 3) : PauliFisher.settingFisher ρ v s = settingFisher ρ v s := by
  unfold PauliFisher.settingFisher settingFisher
  apply Finset.sum_congr rfl
  intro o _
  simp only [outcomeProb, pauliFisherProduct_eq, pauliFisherReadout_eq]

private theorem pauliFisherAverage_eq {n : ℕ} (ρ v : PauliFisher.Operator n) :
    PauliFisher.averageFisher ρ v = averageFisher ρ v := by
  -- The average takes a function of the setting. Rewrite that function by extensionality.
  have hsettings : PauliFisher.settingFisher ρ v = settingFisher ρ v :=
    funext (pauliFisherSetting_eq ρ v)
  unfold PauliFisher.averageFisher averageFisher
  rw [hsettings]

private theorem pauliFisherDensity {n : ℕ} {ρ : PauliFisher.Operator n}
    (hρ : D5.S3.Quantum.Information.SLDSpectralEnergy.IsDensity ρ) :
    PauliFisher.IsDensity ρ := by
  unfold D5.S3.Quantum.Information.SLDSpectralEnergy.IsDensity at hρ
  unfold PauliFisher.IsDensity
  exact hρ

private theorem pauliFisherRankTangent {n r : ℕ} {ρ v : PauliFisher.Operator n}
    (ht : IsRankTangent r ρ v) : PauliFisher.IsRankTangent r ρ v := by
  rcases ht with ⟨γ, hzero, hderiv, hcurve⟩
  refine ⟨γ, hzero, hderiv, ?_⟩
  intro t
  exact ⟨pauliFisherDensity (hcurve t).1, (hcurve t).2⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro r hr
  obtain ⟨c, hc, lowerBound⟩ := h r hr
  refine ⟨c, hc, ?_⟩
  intro n ρ v hρ hrank ht
  rw [← pauliFisherAverage_eq ρ v]
  exact lowerBound n ρ v (pauliFisherDensity hρ) hrank (pauliFisherRankTangent ht)
