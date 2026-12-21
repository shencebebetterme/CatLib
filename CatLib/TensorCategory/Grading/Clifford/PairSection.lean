/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:57:39 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.ActionSection
public import CatLib.TensorCategory.Module.FreeBalanced.Single

/-! # A one-sided section of a restricted action pairing -/
@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    {U V : C} (e : U ⊗ V ≅ 𝟙_ C)

attribute [local instance] left right submodule
variable {D L : ObjectProperty C} [D.IsMonoidal] [RestrictedTensor.RightStable D L]
    {N Q : ObjectProperty M} [Stable D N]
    (mul : ∀ {X}, L X → D (V ⊗ X)) (pull : ∀ {m}, Q m → N (V ⊙ₗ m))
    (act : ∀ {X m}, L X → N m → Q (X ⊙ₗ m))

variable [Stable D Q] (u : L U)

def pairSection : BalancedBifunctor.Splitting (pairing D L N Q act) ⊤ ⊤ where
  U := ⟨U,u⟩
  S := D.lift ((⊤ : ObjectProperty L.FullSubcategory).ι ⋙ L.ι ⋙ tensorLeft V)
    (fun X => mul X.obj.property)
  R := (⊤ : ObjectProperty Q.FullSubcategory).ι ⋙ backAction pull
  closed _ _ := trivial
  act _ _ := trivial
  z := NatIso.ofComponents (fun X => L.isoMk (insert e X.obj.obj))
    (fun {_ _} f => L.hom_ext (insert_natural e f.hom.hom))
  v := NatIso.ofComponents (fun m => Q.isoMk (expand e m.obj.obj)) (by
    intro m n f
    apply Q.hom_ext
    change f.hom.hom ≫ (expand e n.obj.obj).hom =
      (expand e m.obj.obj).hom ≫ (𝟙 U ⊙ₗₘ (V ⊴ₗ f.hom.hom))
    rw [id_actionHom,expand_natural])
  τ {X} _ c := D.isoMk (α_ V X.obj c.obj).symm
  z_tensor {X} _ c := L.hom_ext (insert_tensor e X.obj c.obj)
  w {X} _ n := N.isoMk (αₗ V X.obj n.obj)
  natural {_ _} _ _ f {_ _} g := N.hom_ext (rotate (V := V) f.hom g.hom)
  assoc {X} _ c n := N.hom_ext (rotate_tensor V X.obj c.obj n.obj)
  triangle {X} _ n := by
    apply Q.hom_ext
    change ((insert e X.obj).hom ⊙ₗₘ 𝟙 n.obj) ≫ (αₗ U (V ⊗ X.obj) n.obj).hom ≫
      (𝟙 U ⊙ₗₘ (αₗ V X.obj n.obj).hom) = (expand e (X.obj ⊙ₗ n.obj)).hom
    rw [id_actionHom,actionHom_id,expand_action]

end CatLib.SubcategoryAction
