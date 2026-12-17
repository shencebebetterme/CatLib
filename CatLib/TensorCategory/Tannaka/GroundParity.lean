/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:33:14 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.GroundMonoidal
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Descent of the parity automorphism -/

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

attribute [local instance] FieldExtension.faithful

/-- The counterpart of the original parity on each fiber. -/
def grading (X : C) : D.functor.obj X ⟶ D.functor.obj X := (D.lift_parity X).choose

@[reassoc] theorem grading_comparison (X : C) :
    (E).map (D.grading X) ≫ D.comparison.hom.app X =
      D.comparison.hom.app X ≫ z.asIso.hom.hom.app X :=
  (D.lift_parity X).choose_spec

theorem grading_natural ⦃X Y : C⦄ (f : X ⟶ Y) :
    D.functor.map f ≫ D.grading Y = D.grading X ≫ D.functor.map f := by
  apply (E).map_injective
  apply (cancel_mono (D.comparison.hom.app Y)).mp
  have e : (E).map (D.functor.map f) ≫ D.comparison.hom.app Y =
      D.comparison.hom.app X ≫ F.map f := D.comparison.hom.naturality f
  have n : F.map f ≫ z.asIso.hom.hom.app Y = z.asIso.hom.hom.app X ≫ F.map f :=
    z.asIso.hom.hom.naturality f
  rw [(E).map_comp,(E).map_comp,Category.assoc,Category.assoc,
    grading_comparison,e,grading_comparison_assoc,← Category.assoc,e,Category.assoc,n]

def gradingNat : D.functor ⟶ D.functor where
  app := D.grading
  naturality := D.grading_natural

instance grading_monoidal : D.gradingNat.IsMonoidal := by
  let Z : F ⟶ F := z.asIso.hom.hom
  have : Z.IsMonoidal := z.asIso.hom.isMonoidal
  have e : Functor.whiskerRight D.gradingNat E =
      D.comparison.hom ≫ Z ≫ D.comparison.inv := by
    apply NatTrans.ext
    funext X
    apply (cancel_mono (D.comparison.hom.app X)).mp
    rw [NatTrans.comp_app,NatTrans.comp_app,Category.assoc,Category.assoc,
      Iso.inv_hom_id_app,Category.comp_id]
    exact D.grading_comparison X
  have : (Functor.whiskerRight D.gradingNat E).IsMonoidal := by rw [e]; infer_instance
  exact isMonoidal_of_whiskerRight E D.gradingNat

variable (sq : z * z = 1)
include sq in
theorem grading_square (X : C) : D.grading X ≫ D.grading X = 𝟙 _ := by
  have h : z.asIso.hom.hom.app X ≫ z.asIso.hom.hom.app X = 𝟙 (F.obj X) :=
    congrArg (fun a : TensorAut F => a.asIso.hom.hom.app X) sq
  apply (E).map_injective
  apply (cancel_mono (D.comparison.hom.app X)).mp
  rw [(E).map_comp,(E).map_id,Category.assoc,grading_comparison,
    grading_comparison_assoc,h,Category.comp_id,Category.id_comp]

/-- The descended tensor involution. -/
def involution (sq : z * z = 1) : TensorAut D.functor :=
  Aut.of (LaxMonoidalFunctor.isoOfComponents
    (fun X => ⟨D.grading X,D.grading X,D.grading_square sq X,D.grading_square sq X⟩)
    (fun f => D.grading_natural f) (NatTrans.IsMonoidal.unit (τ := D.gradingNat))
    (NatTrans.IsMonoidal.tensor (τ := D.gradingNat)))

theorem involution_square (sq : z * z = 1) : D.involution sq * D.involution sq = 1 := by
  apply Aut.ext
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  exact funext (D.grading_square sq)

end CatLib.Tannaka.GroundBasis
