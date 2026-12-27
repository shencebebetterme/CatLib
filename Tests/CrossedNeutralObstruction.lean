/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:46:30 +08:00
-/
import CatLib.FusionCategory.Grading.CrossedNeutralObstruction

/-! Recovering the action and products from the neutral component of an actual grading. -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass CatLib.CrossedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ) (hf : γ.IsFaithful)
    {H : Type (u+1)} [Group H] (e : G ≃* H)

example (g : G) :
    letI := B.neutralBraided
    (B.picardModule hf g).carrier = γ.Component g := rfl

example [Finite G] :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (γ.Component 1)
    ∀ (nd : IsMugerNondegenerate (γ.Component 1)) {ρ : H →* BraidedAutEquivClass k (γ.Component 1)}
      {L : Discrete H ⥤ BraidedAut k (γ.Component 1)} [L.Monoidal]
      (d : ∀ g, BraidedAut.cls (L.obj (Discrete.mk g)) = ρ g),
      LiftComparison (γ.component k D 1).ι (Discrete.monoidalFunctor e.toMonoidHom ⋙ L) →
      LiftClasses.HasSectors nd e.toMonoidHom (BraidedAut.liftClass d) (γ.picardMultiplication hf) :=
  B.hasSectors hf e

include hf in
example [Finite G] :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (γ.Component 1)
    ∀ nd : IsMugerNondegenerate (γ.Component 1),
      LiftClasses.sectorObstruction₄ nd e.toMonoidHom (B.neutralLiftClass e) = 0 :=
  B.neutralLiftClass_obstruction₄_eq_zero hf e
