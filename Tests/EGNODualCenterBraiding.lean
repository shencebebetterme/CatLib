import CatLib.TensorCategory.Module.DualCenterBraiding

open CategoryTheory CatLib Limits MonoidalCategory MonoidalLeftAction

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteTensorCategory k C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

example (m : M) (h : ¬ IsZero m) : IsFaithfulModuleCategory C M :=
  DualModuleCategory.faithful_of_nonzero k ⟨m, h⟩

#print axioms DualModuleCategory.braidedCenterOfNonzero
