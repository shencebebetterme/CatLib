/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:32:12 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.GroundFunctor
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Descent of the monoidal constraints by faithful scalar extension -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.GroundBasis

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open FieldExtension
set_option backward.isDefEq.respectTransparency false
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C : Type*} [Category* C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{u} K} [F.Monoidal] {z : TensorAut F} (D : GroundBasis k F z)

local notation "E" => FieldExtension.extension k K

attribute [local instance] FieldExtension.faithful FieldExtension.conservative

/-- Coherence of the lifted matrices follows from coherence after
extension. The latter is transported from the original functor. -/
@[instance_reducible] def lax : D.functor.LaxMonoidal := by
  let := Functor.Monoidal.transport D.comparison.symm
  refine laxMonoidalOfComposite D.functor E D.lift_unit.choose
    (fun X Y => (D.lift_tensor X Y).choose) ?_ ?_
  · apply (cancel_mono (D.identify (𝟙_ C)).hom).mp
    rw [Category.assoc,D.lift_unit.choose_spec,Functor.Monoidal.transport_ε]
    simp [comparison]
  · intro X Y
    apply (cancel_mono (D.identify (X ⊗ Y)).hom).mp
    erw [Category.assoc,(D.lift_tensor X Y).choose_spec,Functor.Monoidal.transport_μ]
    simp [comparison]

attribute [local instance] lax

instance monoidal : D.functor.Monoidal := by
  have eu : IsIso (ε D.functor) := by
    suffices IsIso ((E).map (ε D.functor)) from isIso_of_reflects_iso _ E
    apply (isIso_comp_left_iff (ε E) _).mp
    apply (isIso_comp_right_iff _ (D.identify (𝟙_ C)).hom).mp
    rw [Category.assoc]
    change IsIso (ε E ≫ (E).map D.lift_unit.choose ≫ _)
    rw [D.lift_unit.choose_spec]
    infer_instance
  have em (X Y : C) : IsIso (μ D.functor X Y) := by
    suffices IsIso ((E).map (μ D.functor X Y)) from isIso_of_reflects_iso _ E
    apply (isIso_comp_left_iff (μ E (D.space X) (D.space Y)) _).mp
    apply (isIso_comp_right_iff _ (D.identify (X ⊗ Y)).hom).mp
    rw [Category.assoc]
    change IsIso (μ E (D.space X) (D.space Y) ≫ (E).map (D.lift_tensor X Y).choose ≫ _)
    erw [(D.lift_tensor X Y).choose_spec]
    infer_instance
  exact (Functor.CoreMonoidal.ofLaxMonoidal D.functor).toMonoidal

instance comparison_monoidal : D.comparison.hom.IsMonoidal where
  unit := by
    rw [comp_ε,Category.assoc]
    exact D.lift_unit.choose_spec
  tensor X Y := by
    rw [comp_μ, Category.assoc]
    exact (D.lift_tensor X Y).choose_spec

end CatLib.Tannaka.GroundBasis
