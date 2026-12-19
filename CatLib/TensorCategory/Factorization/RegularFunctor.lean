/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:49:32 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TranslationEvaluation
public import CatLib.TensorCategory.Factorization.Regular
public import CatLib.TensorCategory.Module.RegularMonoidal

/-! # A regular quotient with the kernel module fixed -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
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
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
open RelativeSequence MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] regularLinearModuleCategory

open RelativeSequence.ExteriorRight

/-- The regular slice is the first tensor embedding, up to the unit constraint. -/
def Exact.sliceIso (h : Exact (k := k) i j) : slice h.product ≅ i := by
  let u := (Functor.Monoidal.εIso j).symm
  refine NatIso.ofComponents (fun X => tensorIso (Iso.refl _) u ≪≫ ρ_ (i.obj X)) ?_
  intro X Y g
  change (i.map g ⊗ₘ j.map (𝟙 _)) ≫ (𝟙 _ ⊗ₘ u.hom) ≫ (ρ_ _).hom =
    ((𝟙 _ ⊗ₘ u.hom) ≫ (ρ_ _).hom) ≫ i.map g
  rw [j.map_id,← Category.assoc,tensorHom_comp_tensorHom,Category.comp_id,Category.id_comp,
    Category.assoc,← rightUnitor_naturality,← Category.assoc,← tensorHom_id,
    tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]

theorem Exact.jointTranslations (h : Exact (k := k) i j) : JointTranslations B h.product := by
  let P := j ⋙ ModuleFunctor.regularAction B B
  refine ⟨P,⟨inferInstanceAs (j ⋙ ModuleFunctor.regularAction B B).Monoidal⟩,
    ⟨translationFamilyIso P h.sliceIso ≪≫ ?_⟩⟩
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  rintro ⟨X,x⟩ ⟨Y,y⟩ ⟨f,g⟩
  change (i.obj x ◁ j.map f ≫ i.map g ▷ j.obj Y) ≫ 𝟙 _ = 𝟙 _ ≫ (i.map g ⊗ₘ j.map f)
  rw [Category.id_comp,Category.comp_id,tensorHom_def']

/-- The regular relative exact sequence, with the original regular module fixed. -/
theorem Exact.regular_quotient (h : Exact (k := k) i j) : HasQuotient h.product i :=
  hasQuotient h.product i h.jointTranslations h.regular_exact h.sliceLinear

end CatLib.FiniteFactorization
