/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:58:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Transport of ribbon traces along braided tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Category* D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]

/-- A strong braided functor preserving the twist transports ribbon traces
by conjugation with its unit comparison. -/
theorem trace_braided (r : RibbonStructure C) (s : RibbonStructure D) (F : C ⥤ D)
    [F.Braided] {X : C} (f : X ⟶ X) (twist : F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X)) :
    (s.trace (F.map f)).asHom = ε F ≫ F.map (r.trace f).asHom ≫ η F := by
  rw [s.trace_eq_closure_of_pairing (mapExactPairing F X (Xᘁ : C)),
    r.trace_eq_closure,← twist,← F.map_comp f]
  let Y := (Xᘁ : C)
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫
    F.map (f ≫ r.θ.hom.app X) ▷ F.obj Y ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
    μ F Y X ≫ F.map (ε_ X Y) ≫ η F = _
  erw [Category.assoc,Category.assoc,← Functor.LaxBraided.braided_assoc (F := F),
    μ_natural_left_assoc,Functor.Monoidal.δ_μ_assoc]
  simp only [Y,Functor.map_comp,Category.assoc]

end CatLib.RibbonStructure
