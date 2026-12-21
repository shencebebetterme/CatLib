/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:30:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Pentagon

/-! # Monoidal structure on comodules under tensor-stable equalizers -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)

@[simp] theorem map_id (M N : Comodule H) :
    S.map (𝟙 M) (𝟙 N) = 𝟙 (S.obj M N) := by
  apply S.ext
  rw [S.map_i,Comonad.Coalgebra.id_f,Comonad.Coalgebra.id_f,
    id_tensorHom_id,comp_id,Comonad.Coalgebra.id_f,id_comp]

theorem map_comp {M N P X Y Z : Comodule H} (f : M ⟶ N) (g : X ⟶ Y)
    (h : N ⟶ P) (k : Y ⟶ Z) :
    S.map f g ≫ S.map h k = S.map (f ≫ h) (g ≫ k) := by
  apply S.ext
  rw [Comonad.Coalgebra.comp_f,assoc,S.map_i,S.map_i_assoc,S.map_i,
    tensorHom_comp_tensorHom,Comonad.Coalgebra.comp_f,Comonad.Coalgebra.comp_f]

@[instance_reducible] def monoidal : MonoidalCategory (Comodule H) where
  tensorObj := S.obj
  whiskerLeft X _ _ f := S.map (𝟙 X) f
  whiskerRight f X := S.map f (𝟙 X)
  tensorHom f g := S.map f g
  tensorUnit := unit H
  associator := S.assocIso
  leftUnitor := S.leftUnitor
  rightUnitor := S.rightUnitor
  tensorHom_def f g := by rw [S.map_comp,comp_id,id_comp]
  id_tensorHom_id := S.map_id
  tensorHom_comp_tensorHom := S.map_comp
  whiskerLeft_id := S.map_id
  id_whiskerRight := S.map_id
  associator_naturality := S.assoc_nat
  leftUnitor_naturality := S.left_nat
  rightUnitor_naturality := S.right_nat_map
  pentagon := S.pentagon
  triangle := S.triangle

@[instance_reducible] def forgetOplax :
    letI := S.monoidal
    (tensorComonad H).forget.OplaxMonoidal := by
  let := S.monoidal
  exact {
    «η» := ε[H]
    δ := S.i
    δ_natural_left := fun f Y => (S.wr f Y).symm
    δ_natural_right := fun X f => (S.wl X f).symm
    oplax_associativity := fun X Y Z => (S.assoc_i X Y Z).symm
    oplax_left_unitality := fun X => by
      change (λ_ X.A).inv = (S.leftInv X).f ≫ S.i (unit H) X ≫ ε[H] ▷ X.A
      rw [S.leftInv_i_assoc]
      exact (counital X).symm
    oplax_right_unitality := fun X => by
      change (ρ_ X.A).inv = (S.rightInv X).f ≫ S.i X (unit H) ≫ X.A ◁ ε[H]
      rw [S.rightInv_i_assoc,S.r.right_counital] }

end Cotensor
end CatLib.Bimonad
