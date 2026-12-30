/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:54:57 +08:00
-/
module

public import CatLib.CategoryTheory.AdditiveAdjunction
public import CatLib.CategoryTheory.Linear.Adjoints
public import CatLib.TensorCategory.Dominance.RightExact
public import CatLib.TensorCategory.Condensation.AdjointAlgebra
public import CatLib.TensorCategory.Condensation.AdjointTensor
public import CatLib.TensorCategory.Module.FreeTransport
public import CatLib.TensorCategory.Module.AdjointBimodule

/-! # Modules and bimodules over a dominant image

The right adjoint to a dominant monoidal functor with finite multitensor target induces
an equivalence on modules over every algebra. Neither semisimplicity nor
a braiding is needed for the equivalence itself. For bimodules the
comparison is fully faithful and commutes with all relative tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant
open CategoryTheory TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal]

/-- The equivalence on modules requires neither commutativity nor separability. -/
theorem laxImage_rightAdjoint [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F) (B : D) [MonObj B] :
    (RightModules.laxImage R (Mon.mk B)).IsEquivalence := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact RightModules.laxImage_isEquivalence_of_preservesCoequalizers a (Mon.mk B)

section
variable [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)

/-- The two transported actions remember every bimodule morphism. -/
def bimoduleFullyFaithful (A B : Mon D) : (Bimodule.map R A B).FullyFaithful := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact Bimodule.mapFullyFaithfulOfAdjoint a A B

include a dom in
theorem bimodule_tensorator {A B E : Mon D} (P : Bimod A B) (Q : Bimod B E) :
    IsIso (Bimodule.imageTensorHom R P Q) := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact Bimodule.imageTensorHom_isIso a P Q

/-- For each base the functor on endobimodules is tensor. -/
@[instance_reducible] def bimoduleImageMonoidal (A : Mon D) :
    (Bimodule.map R A A).Monoidal := by
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact Bimodule.mapMonoidalOfAdjoint a A

end

variable [BraidedCategory C] [BraidedCategory D] [F.Braided]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F) (B : D) [MonObj B] [IsCommMonObj B]

/-- The monoidal structure on the module equivalence is the canonical one
induced by the lax tensorator of the right adjoint. -/
@[instance_reducible] def rightModuleImageMonoidal :
    letI := rightAdjoint_comm a B
    (RightModules.laxImage R (Mon.mk B)).Monoidal := by
  letI := rightAdjoint_comm a B
  letI := laxBraidedRightAdjoint a
  let := dom.rightAdjoint_preservesFiniteColimits k a
  let := dom.rightAdjoint_reflectsCoequalizers k a
  exact RightModules.laxImageMonoidalOfPreservesCoequalizers a (CommMon.mk B)

include dom in
/-- For a dominant braided functor the same equivalence is linear and strong
monoidal for every commutative algebra. -/
theorem rightModules_rightAdjoint [F.Linear k] :
    letI := rightAdjoint_comm a B
    let H := RightModules.laxImage R (Mon.mk B)
    H.IsEquivalence ∧ H.Linear k ∧ Nonempty H.Monoidal := by
  let := linear_of_left_adjoint k a
  exact ⟨dom.laxImage_rightAdjoint (k := k) a B, RightModules.map_linear R B k,
    ⟨dom.rightModuleImageMonoidal (k := k) a B⟩⟩

end CatLib.IsDominant
