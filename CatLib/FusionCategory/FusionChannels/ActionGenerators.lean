/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:25:23 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ActionRelation
public import CatLib.CategoryTheory.Semisimple.SchurTensor
public import CatLib.FusionCategory.FusionChannels.SimpleTensorator

/-! # Testing the compatibility of two actions on a family of simple representatives -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory ActionComparison
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- An enumeration of the simple classes over an algebraically closed field
gives a family of orthogonal Schur generators with the specified objects. -/
def ChannelComparison.Labels.generators (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] {I : Type} {V : I → C} (w : Labels V) :
    SchurGenerators k I C :=
  SchurGenerators.ofFullyFaithful k (𝟭 C) (Functor.FullyFaithful.id _) V w.index w.iso
    (split_of_isAlgClosed C k) (IsMultifusionCategory.semisimple k)

/-- Naturality propagates an intertwining equation from a set of Schur
generators, even for an infinite index set. -/
theorem ActionComparison.At.of_generators {I k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear k C] {F : C ⥤ D} {U R : C ⥤ C} {U' R' : D ⥤ D}
    {p : F ⋙ U' ≅ U ⋙ F} {q : F ⋙ R' ≅ R ⋙ F} {f : U ⟶ R} {g : U' ⟶ R'}
    (d : SchurGenerators k I C) [F.Additive] [U'.Additive]
    (t : ∀ i, At p q f g (d.obj i)) (Z : C) : At p q f g Z :=
  NatTrans.congr_app
    (d.generates.natTrans_ext (σ := Functor.whiskerLeft F g ≫ q.hom)
      (τ := p.hom ≫ Functor.whiskerRight f F) t) Z

end CatLib
