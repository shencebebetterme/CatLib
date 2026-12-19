/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:24:38 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FaithfulAction
public import CatLib.TensorCategory.Module.LineatorTransport

/-! # The two first arrows for a regular module -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ActionObstruction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
open RestrictAction
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E]
    (i : A ⥤ B) [i.Monoidal] (F : B ⥤ E) [F.Monoidal]

/-- F itself, as a module functor into the target with action through F. -/
def kernelFunctor :
    letI := RestrictAction.action i B
    letI := RestrictAction.action F E
    letI := RestrictAction.action i E
    ModuleFunctor A B E := by
  letI := RestrictAction.action F E
  let H := (ModuleFunctor.regularAction B E).obj (𝟙_ E)
  let w : H.toFunctor ≅ F := NatIso.ofComponents (fun X => ρ_ (F.obj X)) (by
    intro X Y f
    exact rightUnitor_naturality (F.map f))
  let P : ModuleFunctor B B E := { toFunctor := F, linear := ModuleFunctor.transportLinear B w }
  exact restrict i P

/-- The regular test for the displayed comparisons in Theorem 3.6.
In (ii) the unit identifications of the two relative products turn the
first arrow into F. In (iii) the first arrow is postcomposition by F.
We allow arbitrary comparison equivalences before the last arrow. -/
def Obstructed : Prop :=
  (∀ {U V P Z : Type (v+1)} [Category.{v} U] [Category.{v} V] [Category.{v} P] [Category.{v} Z]
    (I : B ≌ U) (J : E ≌ V) (L : U ⥤ V), (I.functor ⋙ L ≅ F ⋙ J.functor) →
    ∀ (e : V ≌ P) (G : P ⥤ Z) [G.Faithful], ¬ (L ⋙ e.functor ⋙ G).IsEquivalence) ∧
  (letI := RestrictAction.action i B
   letI := RestrictAction.action F E
   letI := RestrictAction.action i E
   ∀ {P Z : Type (v+1)} [Category.{v} P] [Category.{v} Z]
    (e : ModuleFunctor A A E ≌ P) (G : P ⥤ Z) [G.Faithful],
     ¬ ((kernelFunctor i F).postcompose A ⋙ e.functor ⋙ G).IsEquivalence)

theorem obstructed (nf : ¬ F.Full) : Obstructed.{v} i F := by
  refine ⟨?_,?_⟩
  · intro U V P Z _ _ _ _ I J L w e G _
    exact regular_not_equivalence F nf I J L w e G
  · let := RestrictAction.action i B
    let := RestrictAction.action F E
    let := RestrictAction.action i E
    intro P Z _ _ e G _
    exact post_not_equivalence (kernelFunctor i F) nf e G

end CatLib.RelativeSequence.ActionObstruction
