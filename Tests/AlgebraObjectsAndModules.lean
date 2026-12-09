import results.AlgebraObjectsAndModules

open CategoryTheory MonoidalCategory Limits CatLib

section Balanced
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasCoequalizers C]
  {A M N T : C} [MonObj A] [ModObj A N] (r : RightModuleObject A M)

-- Recover a balanced arrow by factoring it and composing with the quotient.
example (f : M ⊗ N ⟶ T) (hf : relativeTensor.Balanced r f) :
    relativeTensor.π r ≫ (relativeTensor.homEquiv r T).symm ⟨f, hf⟩ = f :=
  congrArg Subtype.val ((relativeTensor.homEquiv r T).apply_symm_apply ⟨f, hf⟩)
end Balanced

section InternalEnd
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  {m n : M} {E H : C} (e : ModuleInternalHom C m m E) (h : ModuleInternalHom C m n H)

-- The carrier and action of the right module are the chosen Hom and internal composition.
example : (ModuleInternalHom.homModule e h).A = H := rfl
example : (ModuleInternalHom.homModule e h).a = ModuleInternalHom.composition h e h := rfl
end InternalEnd

#print axioms relativeTensor.homEquiv
#print axioms bimoduleMonoidalCategory
#print axioms MonadSeparation.freeRetract
#print axioms RightModules.semisimple
#print axioms ModuleInternalHom.endAlgebra
#print axioms ModuleInternalHom.reconstructionModuleEquivalence
#print axioms ModuleInternalHom.exists_moduleEquivalence
#print axioms rightModulesEquivalenceOfBimodules
#print axioms existsUnique_moduleFPDimension
