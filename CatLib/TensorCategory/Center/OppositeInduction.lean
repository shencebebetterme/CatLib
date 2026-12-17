/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:44:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import CatLib.FusionCategory.Center.FullCenterComparison
public import CatLib.TensorCategory.Center.CanonicalAlgebraEmbedding

/-! # The canonical central algebra under tensor reversal

The central action identifies the center with the reverse braiding of
the center of the dual. To compare the canonical algebras with the
usual braiding, reverse the tensor order of that dual. The inverse
crossing in the tensorator disappears by commutativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.CenterOpposite
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    {J : Cᴹᵒᵖ ⥤ Center Cᴹᵒᵖ} (b : Center.forget Cᴹᵒᵖ ⊣ J)

local notation "O" => functor C
local notation "A" => TensorFunctor.inducedUnitAlgebra a
local notation "B" => TensorFunctor.inducedUnitAlgebra b

/-- Transpose the reversed counit of induction at the tensor unit. -/
def comparison : ((O).mapMon.obj (A)).X ⟶ (B).X :=
  b.homEquiv _ _ (a.counit.app (𝟙_ C)).mop

@[reassoc]
theorem comparison_fac :
    (comparison a b).f ≫ b.counit.app (𝟙_ Cᴹᵒᵖ) = (a.counit.app (𝟙_ C)).mop :=
  (b.homEquiv _ _).symm_apply_apply _

instance comparison_isIso : IsIso (comparison a b) := by
  apply isIso_of_map_comp_bijective (O)
  intro Z
  let e : (Z.1 ⟶ 𝟙_ C) ≃ (((O).obj Z).1 ⟶ 𝟙_ Cᴹᵒᵖ) :=
    ⟨Quiver.Hom.mop, Quiver.Hom.unmop, fun _ => rfl, fun _ => rfl⟩
  let t := ((a.homEquiv Z (𝟙_ C)).symm.trans e).trans (b.homEquiv ((O).obj Z) _)
  have w : (fun g : Z ⟶ (A).X => (O).map g ≫ comparison a b) = ⇑t := by
    funext g
    apply (b.homEquiv _ _).symm.injective
    change (((O).map g).f ≫ (comparison a b).f) ≫ b.counit.app _ =
      (b.homEquiv ((O).obj Z) (𝟙_ Cᴹᵒᵖ)).symm
        (b.homEquiv ((O).obj Z) (𝟙_ Cᴹᵒᵖ) (e ((a.homEquiv Z _).symm g)))
    rw [Category.assoc, comparison_fac, Equiv.symm_apply_apply]
    rfl
  rw [w]
  exact t.bijective

/-- Commutativity cancels the inverse crossing in the comparison of products. -/
theorem map_mul :
    μ[((O).mapMon.obj (A)).X].f.unmop = μ[(A).X].f := by
  change (Functor.LaxMonoidal.μ (O) (A).X (A).X ≫ (O).map μ[(A).X]).f.unmop = _
  rw [Center.comp_f, unmop_comp, μ_unmop, map_f]
  apply (cancel_epi ((A).X.2.β (A).X.1).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact congrArg Center.Hom.f (IsCommMonObj.mul_comm (A).X).symm

instance comparison_isMonHom : IsMonHom (comparison a b) := by
  apply isMonHom_of_iso_mul (asIso (comparison a b))
  apply (b.homEquiv _ _).symm.injective
  let f := comparison a b
  change (μ[((O).mapMon.obj (A)).X].f ≫ f.f) ≫ b.counit.app _ =
    ((f.f ⊗ₘ f.f) ≫ μ[(B).X].f) ≫ b.counit.app _
  rw [Category.assoc, Category.assoc (f.f ⊗ₘ f.f), FusionCenter.inducedUnit_mul_counit b,
    tensorHom_comp_tensorHom_assoc, show f.f ≫ b.counit.app _ = _ from comparison_fac a b]
  apply Quiver.Hom.unmop_inj
  rw [unmop_comp, map_mul]
  change μ[(A).X].f ≫ a.counit.app (𝟙_ C) = _
  rw [FusionCenter.inducedUnit_mul_counit, unitors_equal]
  rfl

end CatLib.CenterOpposite
