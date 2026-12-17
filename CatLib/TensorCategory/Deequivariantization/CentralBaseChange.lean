/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:38:20 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.TwistAction
public import CatLib.TensorCategory.Module.RightModuleTransport
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Base change for modules over central algebras

A tensor functor `F : C ⥤ D` and a central identification `e : B ≅ F(A)`
act on right modules by sending `M` to `F(M)` with scalars restricted
along `e`. If `F` preserves coequalizers the comparison
`F(M) ⊗_B F(N) ≅ F(M ⊗_A N)` is a strong tensor structure. No braiding
is needed on `C` or `D`.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.Monoidal
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace RightModules

/-- Inverse scalar changes along an algebra isomorphism cancel on each module. -/
def restrictIsoCancel {A B : Mon C} (e : A ≅ B) :
    restrictScalars e.hom.hom ⋙ restrictScalars e.inv.hom ≅ 𝟭 (RightModules B.X) :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl M.A) (by
    change 𝟙 M.A ▷ B.X ≫ M.a =
      (M.A ◁ e.inv.hom ≫ M.A ◁ e.hom.hom ≫ M.a) ≫ 𝟙 M.A
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, ← whiskerLeft_comp_assoc,
      show e.inv.hom ≫ e.hom.hom = 𝟙 _ from congrArg Mon.Hom.hom e.inv_hom_id,
      whiskerLeft_id, Category.id_comp])) (fun f => Monad.Algebra.Hom.ext
        ((Category.comp_id f.f).trans (Category.id_comp f.f).symm))

/-- Restriction along `A ≅ B` is an equivalence `C_B ≌ C_A`. -/
def restrictIsoEquivalence {A B : Mon C} (e : A ≅ B) : RightModules B.X ≌ RightModules A.X :=
  CategoryTheory.Equivalence.mk (restrictScalars e.hom.hom) (restrictScalars e.inv.hom)
    (restrictIsoCancel e).symm (restrictIsoCancel e.symm)

end RightModules

namespace CentralMonObj

/-- An identification `B ≅ F(A)` preserving the crossings against the
image of every object of `C`. -/
structure BaseChange (F : C ⥤ D) [F.Monoidal] (A : Mon C) (B : Mon D)
    [CentralMonObj A.X] [CentralMonObj B.X] where
  /-- The specified algebra isomorphism in `D`. -/
  algebra : B ≅ F.mapMon.obj A
  /-- The half-braidings correspond via the tensorator of `F`. -/
  central (X : C) :
    ((crossing B.X).β (F.obj X)).hom ≫ F.obj X ◁ algebra.hom.hom ≫ μ F X A.X =
      algebra.hom.hom ▷ F.obj X ≫ μ F A.X X ≫ F.map ((crossing A.X).β X).hom

namespace BaseChange
variable {F : C ⥤ D} [F.Monoidal] {A : Mon C} {B : Mon D}
    [CentralMonObj A.X] [CentralMonObj B.X] (e : BaseChange F A B)

/-- The module map `M ↦ (F M, F(ρ_M) ∘ μ ∘ (1 ⊗ e))`. -/
def functor : RightModules A.X ⥤ RightModules B.X :=
  RightModules.laxImage F A ⋙ RightModules.restrictScalars e.algebra.hom.hom

instance [F.IsEquivalence] : e.functor.IsEquivalence := by
  let : (RightModules.laxImage F A).IsEquivalence :=
    inferInstanceAs (RightModules.mapAlgebra F A.X).IsEquivalence
  let : (RightModules.restrictScalars e.algebra.hom.hom).IsEquivalence :=
    (RightModules.restrictIsoEquivalence e.algebra).isEquivalence_functor
  unfold functor
  infer_instance

variable (M N : RightModules A.X)

/-- Left actions induced from the central structures agree with scalar change. -/
@[reassoc] theorem leftAction_obj :
    leftAction (RightModules.action (e.functor.obj N)) =
      e.algebra.hom.hom ▷ F.obj N.A ≫ μ F A.X N.A ≫ F.map (leftAction (RightModules.action N)) := by
  change ((crossing B.X).β (F.obj N.A)).hom ≫ F.obj N.A ◁ e.algebra.hom.hom ≫
    μ F N.A A.X ≫ F.map N.a = _ ≫ _ ≫ F.map (((crossing A.X).β N.A).hom ≫ N.a)
  rw [F.map_comp, ← Category.assoc (F.obj N.A ◁ _), ← Category.assoc, e.central]
  simp only [Category.assoc]

/-- The isomorphism on the two balancing diagrams is `μ_F` on the
codomain and uses `B ≅ F(A)` on the middle factor of the domain. -/
def balanceIso :
    parallelPair ((e.functor.obj M).a ▷ (e.functor.obj N).A)
      ((α_ _ _ _).hom ≫ (e.functor.obj M).A ◁ leftAction (RightModules.action (e.functor.obj N))) ≅
    parallelPair (F.map (M.a ▷ N.A)) (F.map ((α_ _ _ _).hom ≫ M.A ◁
      leftAction (RightModules.action N))) :=
  parallelPairIso _ _ _ _
    (whiskerRightIso (whiskerLeftIso (F.obj M.A) ((Mon.forget D).mapIso e.algebra) ≪≫
      μIso F M.A A.X) (F.obj N.A) ≪≫ μIso F (M.A ⊗ A.X) N.A)
    (μIso F M.A N.A) (by
      change (F.obj M.A ◁ e.algebra.hom.hom ≫ μ F M.A A.X ≫ F.map M.a) ▷ F.obj N.A ≫
        μ F M.A N.A = ((F.obj M.A ◁ e.algebra.hom.hom ≫ μ F M.A A.X) ▷ F.obj N.A ≫
          μ F (M.A ⊗ A.X) N.A) ≫ _
      simp only [comp_whiskerRight, Category.assoc, μ_natural_left]) (by
      change ((α_ _ _ _).hom ≫ F.obj M.A ◁ leftAction (RightModules.action (e.functor.obj N))) ≫
        μ F M.A N.A = ((F.obj M.A ◁ e.algebra.hom.hom ≫ μ F M.A A.X) ▷ F.obj N.A ≫
          μ F (M.A ⊗ A.X) N.A) ≫ _
      rw [leftAction_obj]
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_natural_right,
        F.map_comp, Functor.LaxMonoidal.associativity_assoc]
      erw [associator_naturality_middle_assoc]
      rfl)

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]

/-- Comparison on the carriers of the two relative tensor products. -/
def tensorCarrier : (e.functor.obj M ⊗ e.functor.obj N).A ≅ F.obj (M ⊗ N).A :=
  HasColimit.isoOfNatIso (e.balanceIso M N) ≪≫ PreservesCoequalizer.iso F _ _

@[reassoc] theorem quotient_tensorCarrier :
    tensorQuotient (e.functor.obj M) (e.functor.obj N) ≫ (e.tensorCarrier M N).hom =
      μ F M.A N.A ≫ F.map (tensorQuotient M N) := by
  change colimit.ι _ WalkingParallelPair.one ≫ (HasColimit.isoOfNatIso _).hom ≫ _ = _
  rw [HasColimit.ι_isoOfNatIso_hom_assoc]
  change μ F M.A N.A ≫ coequalizer.π _ _ ≫ coequalizerComparison _ _ F = _
  rw [ι_comp_coequalizerComparison]
  rfl

/-- The comparison is a right `B`-module isomorphism. -/
def tensorIso : e.functor.obj M ⊗ e.functor.obj N ≅ e.functor.obj (M ⊗ N) :=
  Monad.Algebra.isoMk (e.tensorCarrier M N) (by
    let q := tensorQuotient (e.functor.obj M) (e.functor.obj N)
    let t := (e.tensorCarrier M N).hom
    apply (cancel_epi (q ▷ B.X)).mp
    change q ▷ B.X ≫ t ▷ B.X ≫ F.obj (M ⊗ N).A ◁ e.algebra.hom.hom ≫ μ F _ _ ≫ F.map (M ⊗ N).a =
      q ▷ B.X ≫ _ ≫ t
    dsimp only [q, t]
    erw [← comp_whiskerRight_assoc, quotient_tensorCarrier, tensorQuotient_action_assoc,
      quotient_tensorCarrier]
    change _ = (α_ _ _ _).hom ≫ F.obj M.A ◁ (F.obj N.A ◁ e.algebra.hom.hom ≫
      μ F N.A A.X ≫ F.map N.a) ≫ _ ≫ _
    erw [← whisker_exchange_assoc, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      ← F.map_comp, tensorQuotient_action, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
      associator_naturality_right_assoc, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
      Category.assoc, μ_natural_right_assoc, F.map_comp]
    rfl)

omit [PreservesColimitsOfShape WalkingParallelPair F] in
/-- The comparison on units is the specified algebra isomorphism `B ≅ F(A)`. -/
def unitIso : 𝟙_ (RightModules B.X) ≅ e.functor.obj (𝟙_ (RightModules A.X)) :=
  Monad.Algebra.isoMk ((Mon.forget D).mapIso e.algebra) (by
    change e.algebra.hom.hom ▷ B.X ≫ (F.mapMon.obj A).X ◁ e.algebra.hom.hom ≫
      MonObj.mul (X := (F.mapMon.obj A).X) = MonObj.mul (X := B.X) ≫ e.algebra.hom.hom
    rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc])

local notation "V" => Monad.forget (rightModuleMonad A.X)
local notation "U" => Monad.forget (rightModuleMonad B.X)

/-- Base change preserves the tensor product over the corresponding
central algebras. Its tensorator is induced by `μ_F` on the quotient. -/
instance monoidal : e.functor.Monoidal := by
  letI : (e.functor ⋙ U).LaxMonoidal := (inferInstance : ((V) ⋙ F).LaxMonoidal)
  letI (P Q : RightModules B.X) : Epi (μ U P Q) := by
    rw [forget_tensorator]; infer_instance
  letI (P Q S : RightModules B.X) : Epi (μ U P Q ▷ (U).obj S) := by
    rw [forget_tensorator]; infer_instance
  letI : e.functor.LaxMonoidal := by
    apply laxMonoidalOfComposite e.functor U e.unitIso.hom (fun P Q => (e.tensorIso P Q).hom)
    · change (MonObj.one (X := B.X) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ e.algebra.hom.hom =
        ε F ≫ F.map (MonObj.one (X := A.X) ≫ (𝟙 _ ≫ 𝟙 _))
      rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, IsMonHom.one_hom]
      rfl
    · intro P Q
      change μ U _ _ ≫ (e.tensorCarrier P Q).hom = μ F P.A Q.A ≫ F.map (μ V P Q)
      rw [forget_tensorator, quotient_tensorCarrier, forget_tensorator]
  letI : IsIso (ε e.functor) := e.unitIso.isIso_hom
  letI (P Q : RightModules A.X) : IsIso (μ e.functor P Q) := (e.tensorIso P Q).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _

/-- On carriers, the unit comparison of base change is `e : B ⟶ F(A)`. -/
theorem unit_hom : (ε e.functor).f = e.algebra.hom.hom := rfl

/-- Computing the induced tensorator on pure tensors. -/
@[reassoc] theorem quotient_μ :
    tensorQuotient (e.functor.obj M) (e.functor.obj N) ≫ (μ e.functor M N).f =
      μ F M.A N.A ≫ F.map (tensorQuotient M N) := e.quotient_tensorCarrier M N

end BaseChange
end CentralMonObj
end CatLib
