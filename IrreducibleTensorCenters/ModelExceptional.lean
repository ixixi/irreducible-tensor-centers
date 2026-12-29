module

public import IrreducibleTensorCenters.ModelDimension
public import IrreducibleTensorCenters.ModelThree
public import IrreducibleTensorCenters.ModelFour
public import IrreducibleTensorCenters.RealizeThree

/-! # Krull dimensions of the two exceptional families with nine-dimensional spans -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

theorem ThreeChart.familyDim_eq (K : Type) [Field K] [Infinite K] :
    familyDim id (ThreeChart.family K) = 3 := by
  simpa using (ThreeChart.dimChart K).dimension ThreeChart.irred

theorem FourChart.familyDim_eq (K : Type) [Field K] [Infinite K] :
    familyDim id (FourChart.model K) = 3 := by
  simpa using (FourChart.dimChart K).dimension (FourChart.model_irred K)

end IrreducibleTensorCenters
