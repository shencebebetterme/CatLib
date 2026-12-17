/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:26:47 +08:00
-/
module

public import CatLib.TwoCategory.Morita.BimoduleAdjoint
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Maschke
public import CatLib.FusionCategory.ReverseTensor

/-! # Separability of a bimodule presentation of multiplication

Fix the outer actions on the Deligne square and a bimodule functor
presenting the product. The two lineators of the right adjoint, the
bimodule counit, and a section of it are constructed from this data.
This theorem does not require an equivariant lift of the counit as input.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C M : Type*} [Category* C] [MultifusionCategory k C] [Category* M]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
    (F : BimoduleFunctor C C M C) {G : C ⥤ M} (a : F.toFunctor ⊣ G)

/-- A faithful right adjoint gives a split counit in the category of
bimodule functors whenever the target is the regular multifusion category. -/
theorem adjointCounit_split [G.Faithful] :
    ∃ s : BimoduleFunctor.id C C C ⟶ (F.adjoint a).comp F,
      s ≫ F.adjointCounit a = 𝟙 _ := by
  let := center_projective k (𝟙_ (Center C))
  have h : Epi (F.adjointCounit a).hom :=
    show Epi a.counit from NatTrans.epi_of_epi_app _
  exact bimodule_section (F.adjointCounit a)

end

namespace AlgebraObject
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (A : AlgebraObject k)
variable [MonoidalLeftAction A.toMonoidal.base.carrier (TwoVect.tensor A.base A.base).carrier]
    [MonoidalRightAction A.toMonoidal.base.carrier (TwoVect.tensor A.base A.base).carrier]
    [BimoduleCategory A.toMonoidal.base.carrier A.toMonoidal.base.carrier
      (TwoVect.tensor A.base A.base).carrier]
    (m : BimoduleFunctor A.toMonoidal.base.carrier A.toMonoidal.base.carrier
      (TwoVect.tensor A.base A.base).carrier A.toMonoidal.base.carrier)
    (e : m.toFunctor ≅ A.algebra.mul.obj)

/-- Transport the ordinary multiplication adjunction to a bimodule presentation. -/
def presentedAdjunction : m.toFunctor ⊣ (rightAdjointData A.algebra.mul).1.obj :=
  A.mulAdjunction.ofNatIsoLeft e.symm

variable [RigidCategory A.toMonoidal.base.carrier]

/-- The actual right adjoint 1-cell lifts to a bimodule right adjoint. -/
def mulBimoduleAdjoint :
    BimoduleFunctor A.toMonoidal.base.carrier A.toMonoidal.base.carrier A.toMonoidal.base.carrier
      (TwoVect.tensor A.base A.base).carrier :=
  m.adjoint (A.presentedAdjunction m e)

/-- Over the algebraically closed characteristic-zero field the
multiplication counit has a section respecting both outer actions. -/
theorem separable_of_bimodule_product [CharZero k] :
    ∃ s : BimoduleFunctor.id A.toMonoidal.base.carrier A.toMonoidal.base.carrier
        A.toMonoidal.base.carrier ⟶ (A.mulBimoduleAdjoint m e).comp m,
      s ≫ m.adjointCounit (A.presentedAdjunction m e) = 𝟙 _ := by
  let := A.toMonoidal.isMultifusion
  let := MultifusionCategory.ofExisting k A.toMonoidal.base.carrier
  let := A.rightAdjoint_faithful
  exact adjointCounit_split k m (A.presentedAdjunction m e)

end AlgebraObject
end CatLib.TwoCategory.TwoVect
