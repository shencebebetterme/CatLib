/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:23:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.Substitution

/-! # The module action by copowers

The pentagon and triangles reduce to the effect of reassociation and
multiplication by scalars on pure tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}
namespace System
variable (p : System k C)

open ModuleCat.MonoidalCategory

/-- The canonical left action of all ground modules. -/
@[instance_reducible]
def action : MonoidalLeftAction (ModuleCat.{u} k) C where
  actionObj := p.obj
  actionHomLeft a X := p.map a (𝟙 X)
  actionHomRight V {_ _} f := p.map (𝟙 V) f
  actionHom := p.map
  actionAssocIso := p.assocIso
  actionUnitIso := p.unitIso
  actionHom_def a f := by
    rw [← p.map_comp, comp_id, id_comp]
  actionHomRight_id := p.map_id
  id_actionHomLeft := p.map_id
  actionHom_comp := p.map_comp
  actionAssocIso_hom_naturality f g h := by
    apply p.ext_tensor
    intro v w
    rw [p.ι_map_assoc, tensorHom_tmul, p.ι_assoc, p.ι_assoc_assoc, p.ι_map, p.ι_map_assoc]
  actionUnitIso_hom_naturality {X Y} f := by
    apply p.ext
    intro r
    rw [p.ι_unit_assoc, p.ι_map_assoc, ModuleCat.id_apply, p.ι_unit]
    simp
  whiskerLeft_actionHomLeft V {W W'} f X := by
    apply (cancel_mono (p.assocIso V W' X).hom).mp
    rw [assoc, assoc, Iso.inv_hom_id, comp_id]
    apply p.ext_tensor
    intro v w
    rw [p.ι_map_assoc, id_comp, whiskerLeft_apply, p.ι_assoc, p.ι_assoc_assoc, p.ι_map,
      ModuleCat.id_apply, ← assoc, p.ι_map, id_comp]
  whiskerRight_actionHomLeft {W W'} V f X := by
    apply (cancel_mono (p.assocIso W' V X).hom).mp
    rw [assoc, assoc, Iso.inv_hom_id, comp_id]
    apply p.ext_tensor
    intro w v
    rw [p.ι_map_assoc, id_comp, whiskerRight_apply, p.ι_assoc, p.ι_assoc_assoc, p.ι_map, id_comp]
  associator_actionHom V W Z X := by
    apply p.ext_three
    intro v w z
    rw [p.ι_map_assoc, id_comp, associator_hom_apply, p.ι_assoc_assoc, p.ι_map,
      ModuleCat.id_apply, ← assoc, p.ι_assoc, p.ι_assoc_assoc, p.ι_assoc, assoc]
  leftUnitor_actionHom V X := by
    apply p.ext_tensor
    intro r v
    rw [p.ι_map, id_comp, leftUnitor_hom_apply, p.ι_assoc_assoc, p.ι_unit]
    simp
  rightUnitor_actionHom V X := by
    apply p.ext_tensor
    intro v r
    rw [p.ι_map, id_comp, rightUnitor_hom_apply, p.ι_assoc_assoc, p.ι_map,
      ModuleCat.id_apply, ← assoc, p.ι_unit]
    simp

end System
end CatLib.Copower
