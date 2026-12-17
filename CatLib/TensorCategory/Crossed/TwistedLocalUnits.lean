/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:19:22 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalHexagons
public import CatLib.TensorCategory.Crossed.Basic
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # Equivariance and unit constraints of the twisted-local crossing -/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C G : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Group G]
    (A : Mon C) (ρ : G →* End A) [IsCommMonObj A.X] [HasCoequalizers C]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorLeft U)]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorRight U)]

local notation "D" => RightModules A.X
local instance : CentralMonObj A.X := braidedCentralMonObj A
local instance : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩

omit [BraidedCategory C] [IsCommMonObj A.X] [HasCoequalizers C]
  [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorLeft U)]
  [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorRight U)] in
/-- On carriers, the canonical identification of the two orders of twisting is the identity. -/
theorem conjugationIso_carrier (h g : G) (N : D) :
    letI := GaloisAlgebra.action A ρ
    ((conjugationIso D h g).hom.app N).f = 𝟙 N.A := by
  let := GaloisAlgebra.action A ρ
  have eq {a b : G} (p : a = b) : ((eqToIso (congrArg (act D) p)).hom.app N).f = 𝟙 N.A := by
    subst b
    rfl
  simp only [conjugationIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  change 𝟙 N.A ≫ ((eqToIso (congrArg (act D) (show h*g = h*g*h⁻¹*h by simp [mul_assoc]))).hom.app N).f ≫ 𝟙 N.A = 𝟙 N.A
  rw [eq (show h*g = h*g*h⁻¹*h by simp [mul_assoc]), Category.id_comp, Category.id_comp]

/-- Translating the crossed map by `h` conjugates its degree by `h`. -/
theorem twistedCrossing_equivariance (h g : G) (M N : D) (m : IsTwistedLocal A ρ g M) :
    letI := GaloisAlgebra.action A ρ
    letI := monoidalAction A ρ
    μ (act D h) M N ≫ (act D h).map (twistedCrossing A ρ g M N m) ≫
      δ (act D h) ((act D g).obj N) M ≫ (conjugationIso D h g).hom.app N ▷ (act D h).obj M =
        twistedCrossing A ρ _ ((act D h).obj M) ((act D h).obj N) (isTwistedLocal_twist A ρ m h) := by
  let := GaloisAlgebra.action A ρ
  let := monoidalAction A ρ
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient ((twist A ρ h).obj M) ((twist A ρ h).obj N))).mp
  change _ ≫ (twistTensorIso A ρ h M N).hom.f ≫ (twistedCrossing A ρ g M N m).f ≫
    (δ (act D h) _ _).f ≫ ((conjugationIso D h g).hom.app N ▷ (act D h).obj M).f = _ ≫ _
  erw [quotient_twistTensorIso_assoc, quotient_twistedCrossing_assoc A ρ g M N m,
    quotient_twist_δ_assoc A ρ h, quotient_whiskerRight, conjugationIso_carrier, id_whiskerRight,
    Category.id_comp, quotient_twistedCrossing A ρ _ _ _ (isTwistedLocal_twist A ρ m h)]
  rfl

/-- The twisted-locality equation cancels exactly the unit comparison of the degree action. -/
theorem twistedCrossing_unit_right (g : G) (M : D) (m : IsTwistedLocal A ρ g M) :
    letI := GaloisAlgebra.action A ρ
    letI := monoidalAction A ρ
    twistedCrossing A ρ g M (𝟙_ D) m ≫ η (act D g) ▷ M = (ρ_ M).hom ≫ (λ_ M).inv := by
  let := GaloisAlgebra.action A ρ
  let := monoidalAction A ρ
  apply (cancel_mono (λ_ M).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient M (𝟙_ D))).mp
  change _ ≫ (twistedCrossing A ρ g M (𝟙_ D) m).f ≫ (η (act D g) ▷ M).f ≫ (λ_ M).hom.f = _ ≫ (ρ_ M).hom.f
  rw [quotient_twistedCrossing_assoc A ρ g M _ m, quotient_whiskerRight_assoc,
    LocalModules.quotient_leftUnitor, LocalModules.quotient_rightUnitor, twist_η]
  change (β_ M.A A.X).hom ≫ actHom A ρ g ▷ M.A ≫ (β_ A.X M.A).hom ≫ M.a = M.a
  rw [braiding_naturality_left_assoc, ← Category.assoc]
  change (doubleBraiding M.A A.X).hom ≫ M.A ◁ actHom A ρ g ≫ M.a = _
  have nat : M.A ◁ actHom A ρ g ≫ (doubleBraiding M.A A.X).hom =
      (doubleBraiding M.A A.X).hom ≫ M.A ◁ actHom A ρ g := by simp [doubleBraiding]
  rw [← Category.assoc, ← nat, Category.assoc, m, ← whiskerLeft_comp_assoc,
    actHom_comp, inv_mul_cancel, actHom_one, whiskerLeft_id, Category.id_comp]

/-- The degree-one algebra module crosses by its ordinary left and right unitors. -/
theorem twistedCrossing_unit_left (N : D) (m : IsTwistedLocal A ρ 1 (𝟙_ D)) :
    letI := GaloisAlgebra.action A ρ
    twistedCrossing A ρ 1 (𝟙_ D) N m ≫ (oneIso G D).hom.app N ▷ (𝟙_ D) =
      (λ_ N).hom ≫ (ρ_ N).inv := by
  let := GaloisAlgebra.action A ρ
  apply (cancel_mono (ρ_ N).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient (𝟙_ D) N)).mp
  change _ ≫ (twistedCrossing A ρ 1 (𝟙_ D) N m).f ≫ ((oneIso G D).hom.app N ▷ (𝟙_ D)).f ≫
    (ρ_ N).hom.f = _ ≫ (λ_ N).hom.f
  erw [quotient_twistedCrossing_assoc A ρ 1 _ N m, quotient_whiskerRight_assoc,
    LocalModules.quotient_rightUnitor A.X N, LocalModules.quotient_leftUnitor (A := A.X) N]
  change (β_ A.X N.A).hom ≫ 𝟙 N.A ▷ A.X ≫ N.a = (β_ A.X N.A).hom ≫ N.a
  rw [id_whiskerRight, Category.id_comp]

end CatLib.GaloisAlgebra
