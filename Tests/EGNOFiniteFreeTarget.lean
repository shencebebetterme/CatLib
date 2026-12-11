import CatLib.TensorCategory.Tannaka.FiniteFreeTarget

open CatLib CategoryTheory

example {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    (h : IsPositiveSymmetric C) :
    ∃ (F : C ⥤ FGModuleCat ℂ) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ),
      IsTensorFunctor ℂ F ∧ ∀ X, FusionCenter.symmetricDimension ℂ X = Module.finrank ℂ (F.obj X) :=
  exists_braided_finiteFree_of_positive h

#print axioms IsFiberFunctor.finiteTarget
#print axioms exists_braided_finiteFree_of_positive
