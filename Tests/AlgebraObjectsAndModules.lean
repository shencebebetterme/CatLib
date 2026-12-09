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

section Fusion
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

-- Rigidity discharges all preservation hypotheses for the Morita theorem.
example (A B : Mon C) (E : ModuleEquivalence C (RightModules A.X) (RightModules B.X)) :
    AlgebraMoritaEquivalent A B := (algebraMoritaEquivalent_iff A B).2 ⟨E⟩

-- The identity Morita equivalence is witnessed by the regular bimodule.
example (A : Mon C) : Nonempty (ModuleEquivalence C (RightModules A.X) (RightModules A.X)) :=
  (algebraMoritaEquivalent_iff A A).1
    ⟨Bimod.regular A, Bimod.regular A, ⟨Bimod.leftUnitorBimod _⟩, ⟨Bimod.rightUnitorBimod _⟩⟩

-- Semisimplicity applies to actual modules without supplying additional functor instances.
example {A : C} [MonObj A] (sep : IsSeparableAlgebraObject A) (M : RightModules A) :
    IsFiniteSemisimple M := RightModules.semisimple_of_fusion k sep M

example [BraidedCategory C] : IsConnectedEtaleAlgebraObject k (𝟙_ C) :=
  isConnectedEtale_tensorUnit k (IsTensorCategory.unit_scalars (k := k))
end Fusion

section SemisimpleAction
universe v u u'
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type u'} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [FiniteAbelianCategory k M] [LinearModuleCategory C M k] (ss : ∀ Y : M, IsFiniteSemisimple Y)
open scoped MonoidalLeftAction

-- The reconstruction produces the algebra as well as the equivalence.
example : ∃ A : Mon C, Nonempty (ModuleEquivalence C M (RightModules A.X)) :=
  ModuleInternalHom.exists_moduleEquivalence k ss

-- Apply the normalized dimension to an arbitrary acted-on object.
example [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) :
    ∃ d : M → ℝ, (∀ X : C, ∀ Y : M, d (X ⊙ₗ Y) = fusionFPDim k X * d Y) ∧
      ∑ i : SimpleClass M, (d i.rep) ^ 2 = fusionGlobalFPDim (C := C) k := by
  obtain ⟨d, ⟨hd, norm⟩, _⟩ := existsUnique_moduleFPDimension k irr ss
  exact ⟨d, hd.action, norm⟩
end SemisimpleAction

#print axioms relativeTensor.homEquiv
#print axioms bimoduleMonoidalCategory
#print axioms MonadSeparation.freeRetract
#print axioms RightModules.semisimple
#print axioms ModuleInternalHom.endAlgebra
#print axioms ModuleInternalHom.reconstructionModuleEquivalence
#print axioms ModuleInternalHom.exists_moduleEquivalence
#print axioms rightModulesEquivalenceOfBimodules
#print axioms moduleEquivalenceOfBimodules
#print axioms algebraMoritaEquivalent_iff
#print axioms RightModules.semisimple_of_fusion
#print axioms isConnectedEtale_tensorUnit
#print axioms existsUnique_moduleFPDimension
