/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:56:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenterDual
public import CatLib.FusionCategory.Center.CanonicalAlgebra

/-! # Full centers under the Morita equivalence of centers

Let M = C_A, D = C*_M and J : Z(C) → Z(D) be the central action. When J
is an equivalence, the full center of A corresponds as an algebra to I_D(𝟙).
The comparison is obtained by transposing evaluation under U_D ⊣ I_D.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonObj DualModuleCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

/-- A multiplicative isomorphism f : A ≅ B carries η_A to η_B by uniqueness
of the unit of a multiplication. -/
theorem isMonHom_of_iso_mul {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} [MonObj A] [b : MonObj B] (e : A ≅ B)
    (mul : μ[A] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[B]) : IsMonHom e.hom := by
  have same : MonObj.ofIso e = b := by
    apply MonObj.ext
    change (e.inv ⊗ₘ e.inv) ≫ μ[A] ≫ e.hom = _
    rw [mul, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  exact ⟨congrArg (fun m : MonObj B => m.one) same, mul⟩

/-- An arrow f : F(X) → Y is invertible if composing F(g) with f gives
bijections Hom(T,X) ≃ Hom(F(T),Y) for a fully faithful, essentially surjective F. -/
theorem isIso_of_map_comp_bijective {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] {X : C} {Y : D} (f : F.obj X ⟶ Y)
    (h : ∀ T : C, Function.Bijective (fun g : T ⟶ X => F.map g ≫ f)) : IsIso f := by
  let e := F.objObjPreimageIso Y
  obtain ⟨g,hg⟩ := (h _).2 e.hom
  change F.map g ≫ f = e.hom at hg
  let p := e.inv ≫ F.map g
  have right : p ≫ f = 𝟙 Y := by rw [show p = _ from rfl, Category.assoc, hg, e.inv_hom_id]
  refine ⟨p, ?_, right⟩
  obtain ⟨u,hu⟩ := F.map_surjective (f ≫ p)
  have eq : u = 𝟙 X := (h X).1 (by
    change F.map u ≫ f = F.map (𝟙 X) ≫ f
    rw [hu, Category.assoc, right, Category.comp_id, F.map_id, Category.id_comp])
  rw [← hu, eq, F.map_id]

namespace FullCenter
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
variable {I : DualModuleCategory C (RightModules A) k ⥤
    Center (DualModuleCategory C (RightModules A) k)}
    (a : Center.forget (DualModuleCategory C (RightModules A) k) ⊣ I)

/-- The transpose J(Z(A)) → I_D(𝟙) of the universal action on right modules. -/
def canonicalComparison : (J).obj P.obj ⟶ (TensorFunctor.inducedUnitAlgebra a).X :=
  a.homEquiv _ _ (dualEvaluation k P)

theorem canonicalComparison_fac :
    (canonicalComparison k P a).f ≫ a.counit.app (𝟙_ D) = dualEvaluation k P :=
  (a.homEquiv _ _).symm_apply_apply _

instance canonicalComparison_isIso [(J).IsEquivalence] : IsIso (canonicalComparison k P a) := by
  apply isIso_of_map_comp_bijective (J)
  intro Z
  let e := (dualHomEquiv k P Z).trans (a.homEquiv ((J).obj Z) (𝟙_ D))
  have eq : (fun f : Z ⟶ P.obj => (J).map f ≫ canonicalComparison k P a) = ⇑e := by
    funext f
    apply (a.homEquiv _ _).symm.injective
    change (((J).map f).f ≫ (canonicalComparison k P a).f) ≫ a.counit.app _ =
      (a.homEquiv ((J).obj Z) (𝟙_ D)).symm
        (a.homEquiv ((J).obj Z) (𝟙_ D) (dualHomEquiv k P Z f))
    rw [Category.assoc, canonicalComparison_fac, Equiv.symm_apply_apply, dualHomEquiv_apply]
  rw [eq]
  exact e.bijective

/-- Under J the full center multiplication agrees with the canonical product
whose transpose is (ε ⊗ ε) ≫ λ_𝟙. -/
instance canonicalComparison_isMonHom [(J).IsEquivalence] :
    IsMonHom (canonicalComparison k P a) := by
  apply isMonHom_of_iso_mul (asIso (canonicalComparison k P a))
  apply (a.homEquiv _ _).symm.injective
  let f := canonicalComparison k P a
  change (μ[(J).obj P.obj].f ≫ f.f) ≫ a.counit.app _ =
    ((f.f ⊗ₘ f.f) ≫ μ[(TensorFunctor.inducedUnitAlgebra a).X].f) ≫ a.counit.app _
  rw [Category.assoc, Category.assoc, FusionCenter.inducedUnit_mul_counit,
    tensorHom_comp_tensorHom_assoc, show f.f ≫ a.counit.app _ = _ from canonicalComparison_fac k P a,
    dualEvaluation_mul]

end FullCenter
end CatLib
