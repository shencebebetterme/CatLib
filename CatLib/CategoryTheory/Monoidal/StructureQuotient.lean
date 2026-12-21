/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:48:00 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Comparing two tensor structures on an equivalence by a tensor structure on the identity -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

theorem structure_quotient (e : C ≌ D) (M N : e.functor.CoreMonoidal) :
    ∃ P : (𝟭 D).CoreMonoidal,
      P.εIso.hom ≫ N.εIso.hom = M.εIso.hom ∧
      ∀ X Y : C, (P.μIso (e.functor.obj X) (e.functor.obj Y)).hom ≫ (N.μIso X Y).hom =
        (M.μIso X Y).hom := by
  let n := N.toMonoidal
  let r := e.inverseMonoidal
  have a : e.unit.app (𝟙_ C) = ε e.inverse ≫ e.inverse.map N.εIso.hom := by
    have t := NatTrans.IsMonoidal.unit (τ := e.unit)
    rw [id_ε,id_comp] at t
    exact t
  have b (X Y : C) : e.unit.app (X ⊗ Y) =
      (e.unit.app X ⊗ₘ e.unit.app Y) ≫ μ e.inverse _ _ ≫ e.inverse.map (N.μIso X Y).hom := by
    have t := NatTrans.IsMonoidal.tensor (τ := e.unit) X Y
    rw [id_μ,id_comp] at t
    exact t
  let m := M.toMonoidal
  refine ⟨coreMonoidalTransport e.counitIso,?_,?_⟩
  · change ((M.εIso.hom ≫ e.functor.map (ε e.inverse)) ≫ e.counit.app _) ≫ N.εIso.hom =
      M.εIso.hom
    have t := e.functor_unit_comp (𝟙_ C)
    rw [a,Functor.map_comp,Category.assoc] at t
    simp only [Category.assoc]
    rw [← e.counit_naturality N.εIso.hom,t,comp_id]
  · intro X Y
    change ((e.counitInv.app (e.functor.obj X) ⊗ₘ e.counitInv.app (e.functor.obj Y)) ≫
      ((M.μIso _ _).hom ≫ e.functor.map (μ e.inverse _ _)) ≫ e.counit.app _) ≫ _ = _
    have t := e.functor_unit_comp (X ⊗ Y)
    rw [b,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc] at t
    rw [e.counitInv_app_functor,e.counitInv_app_functor]
    simp only [Category.assoc]
    rw [← e.counit_naturality (N.μIso X Y).hom,← Category.assoc (e.functor.map _ ⊗ₘ e.functor.map _),
      show (_ ⊗ₘ _) ≫ (M.μIso (e.inverse.obj (e.functor.obj X)) (e.inverse.obj (e.functor.obj Y))).hom =
        (M.μIso X Y).hom ≫ e.functor.map (e.unit.app X ⊗ₘ e.unit.app Y) from
        μ_natural e.functor (e.unit.app X) (e.unit.app Y),Category.assoc,t,comp_id]

end CatLib
