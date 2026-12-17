/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:22:47 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Retract

/-! # Detecting a strong left adjoint on free objects

Consider composable lax monoidal right adjoints. Suppose the left adjoints
to the outer functor and to the composite are strong, and every intermediate
object is a retract of an object coming from the first left adjoint. Then
the remaining left adjoint is also strong. -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

section Uniqueness
variable {F K : C ⥤ D} {U : D ⥤ C} [F.OplaxMonoidal] [K.Monoidal] [U.LaxMonoidal]
  (a : F ⊣ U) (b : K ⊣ U) [a.IsMonoidal] [b.IsMonoidal]
include a b

theorem isIso_oplaxUnit_of_leftAdjoint : IsIso (η F) := by
  have h : η F = (a.leftAdjointUniq b).hom.app _ ≫ η K := by
    apply (a.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      a.unit_app_unit_comp_map_η, ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app,
      b.unit_app_unit_comp_map_η]
  rw [h]
  infer_instance

theorem isIso_oplaxTensor_of_leftAdjoint (X Y : C) : IsIso (δ F X Y) := by
  let t := (a.leftAdjointUniq b).hom
  have h : δ F X Y ≫ (t.app X ⊗ₘ t.app Y) = t.app (X ⊗ Y) ≫ δ K X Y := by
    apply (a.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, a.unit_app_tensor_comp_map_δ_assoc]
    rw [← μ_natural, ← Category.assoc, tensorHom_comp_tensorHom, ← Category.assoc]
    dsimp only [t]
    rw [Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.unit_leftAdjointUniq_hom_app,
      Adjunction.unit_leftAdjointUniq_hom_app, b.unit_app_tensor_comp_map_δ]
  apply (isIso_comp_right_iff _ (t.app X ⊗ₘ t.app Y)).mp
  rw [h]
  infer_instance

end Uniqueness

theorem isIso_oplaxTensor_of_retract {F : D ⥤ E} [F.OplaxMonoidal]
    {X Y X' Y' : D} (r : Retract X X') (s : Retract Y Y') [IsIso (δ F X' Y')] :
    IsIso (δ F X Y) := by
  refine ⟨⟨(F.map r.i ⊗ₘ F.map s.i) ≫ inv (δ F X' Y') ≫ F.map (r.r ⊗ₘ s.r), ?_, ?_⟩⟩
  · rw [δ_natural_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
      tensorHom_comp_tensorHom, r.retract, s.retract]
    simp
  · rw [Category.assoc, Category.assoc, ← δ_natural, IsIso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom, ← Functor.map_comp, ← Functor.map_comp, r.retract, s.retract]
    simp

/-- Strong monoidality descends from the composite with a functor whose
essential image generates under retracts. -/
theorem monoidalOfAdjointComposite {J : C ⥤ D} {K : C ⥤ E} {L : D ⥤ E}
    {U : D ⥤ C} {R : E ⥤ D} [U.LaxMonoidal] [R.LaxMonoidal] [J.Monoidal] [K.Monoidal]
    (a : J ⊣ U) (b : L ⊣ R) (d : K ⊣ R ⋙ U) [a.IsMonoidal] [d.IsMonoidal]
    (gen : ∀ X, ∃ Y, Nonempty (Retract X (J.obj Y))) : Nonempty L.Monoidal := by
  let := b.leftAdjointOplaxMonoidal
  have : IsIso (η L) := by
    apply (isIso_comp_left_iff (L.map (η J)) _).mp
    exact isIso_oplaxUnit_of_leftAdjoint (a.comp b) d
  have (X Y : D) : IsIso (δ L X Y) := by
    obtain ⟨M, ⟨r⟩⟩ := gen X
    obtain ⟨N, ⟨s⟩⟩ := gen Y
    have : IsIso (δ L (J.obj M) (J.obj N)) := by
      apply (isIso_comp_left_iff (L.map (δ J M N)) _).mp
      exact isIso_oplaxTensor_of_leftAdjoint (a.comp b) d M N
    exact isIso_oplaxTensor_of_retract r s
  exact ⟨Functor.Monoidal.ofOplaxMonoidal L⟩

end CatLib
