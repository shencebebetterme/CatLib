/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:23:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.CategoryTheory.Abelian.ProductLimits

/-! # Componentwise monoidal actions (EGNO 7.3.4) -/

@[expose] public section
namespace CatLib.ModuleDirectSum

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

set_option backward.isDefEq.respectTransparency false

/-- The diagonal action uses the given associator and unitor in each coordinate. -/
scoped instance action : MonoidalLeftAction C (M × N) where
  actionObj x m := (x ⊙ₗ m.1, x ⊙ₗ m.2)
  actionHomLeft f m := ⟨f ⊵ₗ m.1, f ⊵ₗ m.2⟩
  actionHomRight x {_ _} g := ⟨x ⊴ₗ g.1, x ⊴ₗ g.2⟩
  actionHom f g := ⟨f ⊙ₗₘ g.1, f ⊙ₗₘ g.2⟩
  actionAssocIso x y m := (αₗ x y m.1).prod (αₗ x y m.2)
  actionUnitIso m := (λₗ[C] m.1).prod (λₗ[C] m.2)
  actionHom_def f g := Prod.hom_ext
    (actionHom_def f g.1)
    (actionHom_def f g.2)
  actionHomRight_id x m := Prod.hom_ext
    (actionHomRight_id x m.1)
    (actionHomRight_id x m.2)
  id_actionHomLeft x m := Prod.hom_ext
    (id_actionHomLeft x m.1)
    (id_actionHomLeft x m.2)
  actionHom_comp f g p q := Prod.hom_ext
    (actionHom_comp f g p.1 q.1)
    (actionHom_comp f g p.2 q.2)
  actionAssocIso_hom_naturality f g h := Prod.hom_ext
    (actionAssocIso_hom_naturality f g h.1)
    (actionAssocIso_hom_naturality f g h.2)
  actionUnitIso_hom_naturality f := Prod.hom_ext
    (actionUnitIso_hom_naturality (C := C) f.1)
    (actionUnitIso_hom_naturality (C := C) f.2)
  whiskerLeft_actionHomLeft x {_ _} f m := Prod.hom_ext
    (whiskerLeft_actionHomLeft x f m.1)
    (whiskerLeft_actionHomLeft x f m.2)
  whiskerRight_actionHomLeft x f m := Prod.hom_ext
    (whiskerRight_actionHomLeft x f m.1)
    (whiskerRight_actionHomLeft x f m.2)
  associator_actionHom x y z m := Prod.hom_ext
    (associator_actionHom x y z m.1)
    (associator_actionHom x y z m.2)
  leftUnitor_actionHom x m := Prod.hom_ext
    (leftUnitor_actionHom x m.1)
    (leftUnitor_actionHom x m.2)
  rightUnitor_actionHom x m := Prod.hom_ext
    (rightUnitor_actionHom x m.1)
    (rightUnitor_actionHom x m.2)

/-- Fixing the module variable gives the pairing of the original functors. -/
theorem actionRight_eq (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (m : M × N) :
    actionRight C m = (actionRight C m.1).prod' (actionRight C m.2) := rfl

end CatLib.ModuleDirectSum
