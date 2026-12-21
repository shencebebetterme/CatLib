/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:09:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Interchange
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Representation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Counit
public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations

/-! # Cocommutativity is exactly the comonoidal comonad criterion -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

def ComonoidalComonad (T : Comonad C) [T.toFunctor.OplaxMonoidal] : Prop :=
  IsComonoidal T.ε ∧ IsComonoidal T.δ

namespace LaxCentralCoalgebra
open Induced
variable [ComonObj H] (r : LaxCentralCoalgebra H)

theorem scalar_comonoidal :
    letI : (tensorComonad H).toFunctor.OplaxMonoidal := r.oplax
    IsComonoidal (tensorComonad H).ε := by
  let : (tensorComonad H).toFunctor.OplaxMonoidal := r.oplax
  exact ⟨comp_id _,fun X Y => (comp_id _).trans (r.scalar_tensor X Y).symm⟩

/-- Lemma 6.2. No inverse crossing or exactness assumption is needed. -/
theorem comonad_iff :
    letI : (tensorComonad H).toFunctor.OplaxMonoidal := r.oplax
    ComonoidalComonad (tensorComonad H) ↔ Δ[H] ≫ r.s H = Δ[H] := by
  let : (tensorComonad H).toFunctor.OplaxMonoidal := r.oplax
  rw [← r.delta_iff]
  refine ⟨fun h => h.2.tensor,fun h => ⟨r.scalar_comonoidal,?_,h⟩⟩
  let T := tensorComonad H
  change T.δ.app (𝟙_ C) ≫ T.map (T.ε.app (𝟙_ C)) ≫ T.ε.app (𝟙_ C) = T.ε.app (𝟙_ C)
  rw [← assoc,T.right_counit,id_comp]

end LaxCentralCoalgebra

namespace Induced
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]

theorem comonoidal [∀ X, IsIso (u a X)] :
    letI := coalgebra F
    letI : (tensorComonad (F.obj (𝟙_ C))).toFunctor.OplaxMonoidal := (central a).oplax
    letI : a.toComonad.toFunctor.OplaxMonoidal := inferInstanceAs (U ⋙ F).OplaxMonoidal
    ComonoidalComonad (tensorComonad (F.obj (𝟙_ C))) ∧
      IsComonoidal (comparison a).hom.toNatTrans := by
  let := coalgebra F
  let : (tensorComonad (F.obj (𝟙_ C))).toFunctor.OplaxMonoidal := (central a).oplax
  let : a.toComonad.toFunctor.OplaxMonoidal := inferInstanceAs (U ⋙ F).OplaxMonoidal
  exact ⟨(central a).comonad_iff.mpr (cocommutative a),comparison_unit a,comparison_tensor a⟩

end Induced
end CatLib.Bimonad
