/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:57:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.RegularScalar
public import CatLib.FusionCategory.Center.InducedModuleTensor
public import CatLib.TensorCategory.Center.Finite
public import CatLib.TensorCategory.Module.FullCenterFamilies

/-! # Canonical induction acts on the regular module -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open FusionCenter
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "R" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapMon (Center.forget C)) (TensorFunctor.inducedUnitAlgebra a)

private def trivialRight (m : C) : RightModules (𝟙_ C) :=
  RightModules.ofAction {
    act := (ρ_ m).hom
    unit := by change m ◁ 𝟙 _ ≫ _ = _; simp
    assoc := by
      change m ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ m).hom = _
      monoidal }

/-- A generalized element of the canonical algebra acts by moving
through the object and then applying the counit. -/
def canonicalOperations : ActionEnd.NaturalAction (R) C where
  act := centralFamily (L).X (a.counit.app _) ≫ (rightUnitorNatIso C).hom
  one m := by
    let e : (L).X.1 ⟶ 𝟙_ C := a.counit.app (𝟙_ C)
    let f := η[(L).X]
    change (𝟙 _ ≫ f.f) ▷ m ≫ (((L).X.2.β m).hom ≫ m ◁ e) ≫ (ρ_ m).hom = (λ_ m).hom
    rw [id_comp,assoc ((L).X.2.β m).hom,← assoc,f.comm,assoc,← whiskerLeft_comp_assoc]
    erw [inducedUnit_one_counit a]
    change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ m ◁ 𝟙 _ ≫ (ρ_ m).hom = _
    simp
  mul m := by
    let e : (L).X.1 ⟶ 𝟙_ C := a.counit.app (𝟙_ C)
    let f := μ[(L).X]
    let X := (L).X
    let p := fun n : C => ((X.2.β n).hom ≫ n ◁ e) ≫ (ρ_ n).hom
    change (𝟙 _ ≫ f.f) ▷ m ≫ ((X.2.β m).hom ≫ m ◁ e) ≫ (ρ_ m).hom =
      (α_ X.1 X.1 m).hom ≫ X.1 ◁ p m ≫ p m
    rw [id_comp,assoc (X.2.β m).hom,← assoc,f.comm,assoc,← whiskerLeft_comp_assoc]
    erw [inducedUnit_mul_counit a]
    have h := centralMap_unit X e
    have z := congrArg Monad.Algebra.Hom.f
      (FullCenter.operationHom_product e e h h (trivialRight m))
    let q := (X.2.β m).hom ≫ m ◁ e ≫ (ρ_ m).hom
    change _ = (α_ X.1 X.1 m).hom ≫ (𝟙 _ ⊗ₘ q) ≫ q at z
    have eq : q = p m := (assoc _ _ _).symm
    rw [eq] at z
    rw [id_tensorHom] at z
    exact z


end

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "R" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapMon (Center.forget C)) (TensorFunctor.inducedUnitAlgebra a)

theorem canonicalOperations_unit :
    (canonicalOperations a).atUnit = a.counit.app (𝟙_ C) := by
  let X := (TensorFunctor.inducedUnitAlgebra a).X
  let e : X.1 ⟶ 𝟙_ C := a.counit.app (𝟙_ C)
  change (ρ_ X.1).inv ≫ ((X.2.β (𝟙_ C)).hom ≫ (𝟙_ C) ◁ e) ≫ (ρ_ (𝟙_ C)).hom = e
  simp only [HalfBraiding.β_unit_hom,assoc,Iso.inv_hom_id_assoc]
  rw [← unitors_equal,leftUnitor_naturality,Iso.inv_hom_id_assoc]

include k in
theorem canonical_evaluation (T : C) :
    Function.Bijective (fun f : T ⟶ (R).X =>
      (tensoringLeft C).map f ≫ (canonicalOperations a).act) := by
  choose E ev bij using fun V : C => exists_end k V
  let P := ofBijective E ev bij
  let i := inductionComparison P a (𝟙_ C)
  let : IsIso i := inductionComparison_isIso P a (𝟙_ C)
  let b := ((Iso.refl T).homCongr (asIso i)).trans (P.homEquiv T (𝟙_ C))
  let e := b.trans ((Iso.refl (tensorLeft T)).homCongr (rightUnitorNatIso C))
  have w : (fun f : T ⟶ (R).X => (tensoringLeft C).map f ≫ (canonicalOperations a).act) =
      ⇑e := by
    funext f
    change _ = 𝟙 _ ≫ P.homEquiv T (𝟙_ C) (𝟙 _ ≫ f ≫ i) ≫ (rightUnitorNatIso C).hom
    rw [id_comp,id_comp]
    ext m
    change f ▷ m ≫ (((I.obj (𝟙_ C)).2.β m).hom ≫ m ◁ a.counit.app _) ≫ (ρ_ m).hom =
      (P.homEquiv _ _ (f ≫ i)).app m ≫ (ρ_ m).hom
    rw [P.homEquiv_app,comp_whiskerRight,assoc (f ▷ m) (i ▷ m),assoc (f ▷ m)]
    exact congrArg (f ▷ m ≫ ·) (congrArg (· ≫ (ρ_ m).hom)
      (endLift_evaluation P (I.obj _) (a.counit.app _) m).symm)
  rw [w]
  exact e.bijective

include k in
theorem canonical_detects : (canonicalOperations a).DetectsZero := by
  intro T f h
  apply (canonical_evaluation (k := k) a T).injective
  ext m
  change (canonicalOperations a).eval f m =
    (0 : T ⟶ (R).X) ▷ m ≫ (canonicalOperations a).act.app m
  rw [h,MonoidalPreadditive.zero_whiskerRight,zero_comp]

open ActionEnd
theorem canonical_interpolates [IsAlgClosed k] : (canonicalOperations a).Interpolates := by
  let := regularLinearModuleCategory k (C := C)
  have ex : IsExactModuleAction C C := fun P _ X => projective_tensor_right P X
  intro T _ v
  obtain ⟨f,h⟩ := operations_interpolate ex T v
  obtain ⟨g,w⟩ := (canonical_evaluation (k := k) a T).surjective
    ((tensoringLeft C).map f ≫ (operations k C C).act)
  exact ⟨g,fun i => (congrArg (fun t => t.app i.rep) w).trans (h i)⟩

end CatLib.CentralEnd
