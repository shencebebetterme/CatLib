import CatLib.FusionCategory.Symmetric.OddDimension

open CatLib CategoryTheory

example {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {n : ℕ} (h : fusionGlobalFPDim (C := C) ℂ = n) (ho : Odd n) : IsTannakian ℂ C :=
  isTannakian_of_odd_fpDim h ho

#print axioms FusionGrading.neutral_eq_top_or_twice_fpDim
#print axioms FusionGrading.neutral_eq_top_of_odd_fpDim
#print axioms isTannakian_of_odd_fpDim
