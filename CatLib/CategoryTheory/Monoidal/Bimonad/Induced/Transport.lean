/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:48:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Comparison
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Move

/-! # Transport of the tensor product along the comonadic comparison -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a
open LaxCentralCoalgebra
variable [U.Monoidal] [a.IsMonoidal] [∀ X, IsIso (u a X)]
    [(Comonad.comparison a).IsEquivalence]
attribute [local instance] coalgebra
open Functor.LaxMonoidal

section
variable {B : Type*} [Category* B] (E : C ≌ B)

theorem transport_mu (X Y : C) :
    μ (Monoidal.equivalenceTransported E).functor X Y =
      E.functor.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y) := by
  let Z := E.inverse.obj (E.functor.obj X) ⊗ E.inverse.obj (E.functor.obj Y)
  change E.counitInv.app (E.functor.obj Z) ≫
    E.functor.map (E.unitInv.app Z ≫ (E.unitInv.app X ⊗ₘ E.unitInv.app Y)) = _
  rw [E.counitInv_app_functor,← E.functor.map_comp,← assoc,
    show E.unit.app Z ≫ E.unitInv.app Z = 𝟙 _ from E.unitIso.hom_inv_id_app Z,id_comp]

theorem transport_epsilon :
    ε (Monoidal.equivalenceTransported E).functor = 𝟙 _ := by
  change E.counitInv.app (E.functor.obj (𝟙_ C)) ≫ E.functor.map (E.unitInv.app _) = _
  rw [E.counitInv_app_functor,← E.functor.map_comp,
    show E.unit.app (𝟙_ C) ≫ E.unitInv.app (𝟙_ C) = 𝟙 _ from E.unitIso.hom_inv_id_app _,
    E.functor.map_id]
  rfl

end

variable (p : MiddleLimit F)

def product (M N : Comodule H) : (central a).Product M N :=
  (K_product a ((K a).inverse.obj M) ((K a).inverse.obj N) p).move
    ((K a).counitIso.app M) ((K a).counitIso.app N)

include p in
theorem cotensorable (q : MiddleStable F) : (central a).Cotensorable := by
  intro M N
  refine ⟨⟨⟨_,(product a p M N).limit⟩⟩,?_⟩
  apply move_preserves _ ((K a).counitIso.app M) ((K a).counitIso.app N)
  dsimp only [Functor.comp_obj]
  rw [K_first,K_second]
  exact q _ _

theorem product_map (X Y : C) :
    (Comonad.Coalgebra.Hom.f (μ (Monoidal.equivalenceTransported (K a)).functor X Y)) ≫
      δ F X Y =
    (product a p ((K a).functor.obj X) ((K a).functor.obj Y)).incl := by
  rw [transport_mu]
  let E := K a
  change F.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y) ≫ _ =
    δ F _ _ ≫ ((E.counit.app (E.functor.obj X)).f ⊗ₘ (E.counit.app (E.functor.obj Y)).f)
  rw [E.counit_app_functor,E.counit_app_functor]
  exact (δ_natural F (E.unitInv.app X) (E.unitInv.app Y)).symm

end CatLib.Bimonad.Induced
