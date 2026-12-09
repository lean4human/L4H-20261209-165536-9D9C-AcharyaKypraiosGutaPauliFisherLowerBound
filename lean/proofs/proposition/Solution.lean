-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Tomography.PauliFisherGHZRefutation

open scoped BigOperators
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

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, PauliFisher.IsRankTangent, IsRankTangent,
    PauliFisher.IsDensity, D5.S3.Quantum.Information.SLDSpectralEnergy.IsDensity,
    PauliFisher.averageFisher, averageFisher, PauliFisher.settingFisher, settingFisher,
    outcomeProb, PauliFisher.readout, D5.S3.Quantum.Recovery.ProductPrefixRigidity.readout,
    pauliFisherProduct_eq] using result
