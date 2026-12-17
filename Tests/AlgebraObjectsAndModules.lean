/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:23:21 +08:00
-/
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

section RegularAction
variable {C : Type*} [Category* C] [MonoidalCategory C] (m n : C) [HasRightDual m]

-- For the regular action the closed formula already gives the universal bijection.
example (X : C) : (X ⟶ n ⊗ mᘁ) ≃ (X ⊗ m ⟶ n) :=
  (ModuleInternalHom.regular m n).homEquiv
end RegularAction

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

-- In [𝟙,S] the simple S occurs once, even over a field where End(S) can be larger than k.
example (s : SimpleClass C) : ModuleInternalHom.simpleMultiplicity k (𝟙_ C) s.rep s = 1 := by
  have : Nontrivial (s.rep ⟶ s.rep) := ⟨𝟙 _, 0, id_nonzero _⟩
  change Module.finrank k (s.rep ⊗ 𝟙_ C ⟶ s.rep) / Module.finrank k (s.rep ⟶ s.rep) = 1
  rw [(Linear.homCongr k (ρ_ s.rep) (Iso.refl s.rep)).finrank_eq, Nat.div_self Module.finrank_pos]
end Fusion

noncomputable section FusionInternalHom
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] (m n : M)
open scoped MonoidalLeftAction

-- The witness works without choosing a representing object or enumerating the simples.
example (X : C) : (X ⟶ ModuleInternalHom.fusionObject (C := C) k m n) ≃ (X ⊙ₗ m ⟶ n) :=
  (ModuleInternalHom.fusionWitness (C := C) k m n).homEquiv

example {H : C} (h : ModuleInternalHom C m n H) :
    H ≅ ModuleInternalHom.fusionObject (C := C) k m n := ModuleInternalHom.isoFusionObject k h

example : (ModuleInternalHom.fusionEnd (C := C) k m).X =
    ModuleInternalHom.fusionObject (C := C) k m m := rfl

attribute [local instance] FiniteAbelianCategory.finite_simples
-- Vanishing on all simples gives an empty biproduct as witness.
example (vanish : ∀ s : SimpleClass C, Module.finrank k (s.rep ⊙ₗ m ⟶ n) = 0) :
    ModuleInternalHom C m n (SimpleClass.biproduct fun _ : SimpleClass C => 0) :=
  ModuleInternalHom.ofSimpleMultiplicities k m n _ (fun s => by simp [vanish s])

-- Over an algebraically closed field a Hom dimension indexes the repeated copies.
example [IsAlgClosed k] :
    ModuleInternalHom C m n (SimpleClass.biproduct fun s : SimpleClass C =>
      Module.finrank k (s.rep ⊙ₗ m ⟶ n)) :=
  ModuleInternalHom.fusionWitnessOfSplit k (split_of_isAlgClosed C k) m n
end FusionInternalHom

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
#print axioms ModuleInternalHom.regular
#print axioms ModuleInternalHom.simpleMultiplicity_mul_end_finrank
#print axioms ModuleInternalHom.fusionWitness
#print axioms ModuleInternalHom.fusionWitnessOfSplit
#print axioms ModuleInternalHom.isoFusionObject
#print axioms ModuleInternalHom.fusionEnd
#print axioms ModuleInternalHom.reconstructionModuleEquivalence
#print axioms ModuleInternalHom.exists_moduleEquivalence
#print axioms rightModulesEquivalenceOfBimodules
#print axioms moduleEquivalenceOfBimodules
#print axioms algebraMoritaEquivalent_iff
#print axioms RightModules.semisimple_of_fusion
#print axioms isConnectedEtale_tensorUnit
#print axioms existsUnique_moduleFPDimension
