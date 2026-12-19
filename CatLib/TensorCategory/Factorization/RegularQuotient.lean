/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:39:00 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FunctorPresentation
public import CatLib.TensorCategory.Factorization.InducedAction

/-! # The quotient of the exact sequence associated to a factorization -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open RelativeSequence RightModules tensorByBimodule
attribute [local instance] Bimodule.linearModuleCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A Q : Type*} [Category.{u} A] [Category.{u} Q]
    [FiniteTensorCategory k A] [FiniteTensorCategory k Q]

/-- The regular dual identifies the reversed quotient with the first factor. -/
def firstFactor (q : DualModel k A A Q) : Qᴹᵒᵖ ⥤ A :=
  unmopFunctor Q ⋙ q.base.functor

open Functor.LaxMonoidal

instance firstFactor_monoidal (q : DualModel k A A Q) : (firstFactor q).Monoidal := by
  let := q.monoidal
  let H := ModuleFunctor.regularDualEquivalence k A
  let : H.functor.Monoidal := inferInstanceAs (ModuleFunctor.regularDualEquivalence k A).functor.Monoidal
  let : H.inverse.Monoidal := H.inverseMonoidal
  let G := q.equiv.functor ⋙ H.inverse
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := (Functor.Monoidal.εIso G).unmop
    μIso X Y := (Functor.Monoidal.μIso G Y.unmop X.unmop).unmop
    μIso_hom_natural_left := fun f Y => congrArg Quiver.Hom.unmop (μ_natural_right G Y.unmop f.unmop)
    μIso_hom_natural_right := fun X g => congrArg Quiver.Hom.unmop (μ_natural_left G g.unmop X.unmop)
    associativity := fun X Y Z => congrArg Quiver.Hom.unmop
      (associativity_inv G Z.unmop Y.unmop X.unmop)
    left_unitality := fun X => congrArg Quiver.Hom.unmop (right_unitality G X.unmop)
    right_unitality := fun X => congrArg Quiver.Hom.unmop (left_unitality G X.unmop) }

variable [IsAlgClosed k] {C L : Type*} {B : Type (u+1)}
    [Category.{u} C] [Category.{u} B] [Category.{u} L]
    [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [MonoidalLeftAction C L] [LinearModuleCategory C L k]
    (i : A ⥤ B) [i.Monoidal] [i.Additive] [IsTensorFunctor k i] [i.Full]
    (j : C ⥤ B) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full]
    (R : Mon C) (q : DualModel k A A Q) (h : Exact (k := k) i j)
    (F : ModuleEquivalence C L (RightModules R.X))

/-- On exterior pairs the restricted action is exactly the module pairing. -/
def regularPair :
    letI := RestrictAction.action (firstFactor q ⋙ i) (RightModules (j.mapMon.obj R).X)
    FreeModulePresentation.pair Qᴹᵒᵖ (F.toFunctor ⋙ laxImage j R) ≅
      ((unmopFunctor Q).prod (𝟭 L)) ⋙ (h.inducedProduct i j R q F).tensor.obj :=
  Iso.refl _

end CatLib.FiniteFactorization
