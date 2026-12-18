/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:05:21 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CenterDescent

/-! # Equations for blocks on a pair of central objects -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
universe u
variable {k : Type u} [Field k]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
  (T : DeligneTensorProduct.{u,u+1} k C C D)
local notation "J" => T.tensor.obj

theorem map_scalars {X : C} (f g : X ⟶ X) (a b : k) :
    (J).map ((a • f) ×ₘ (b • g)) = (a*b) • (J).map (f ×ₘ g) := by
  rw [← T.exteriorHomEquiv_tmul,← T.exteriorHomEquiv_tmul,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,map_smul,map_smul,smul_smul]

theorem map_nonzero {X : C} (f g : X ⟶ X) (nf : f ≠ 0) (ng : g ≠ 0) :
    (J).map (f ×ₘ g) ≠ 0 := by
  rw [← T.exteriorHomEquiv_tmul]
  apply (map_ne_zero_iff _ (T.exteriorHomEquiv X X X X).injective).mpr
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one k ng
  let R := (TensorProduct.rid k (X ⟶ X)).toLinearMap.comp (φ.lTensor _)
  exact fun h => nf (by simpa [R,e] using congrArg R h)

theorem map_zero_left {X : C} (g : X ⟶ X) : (J).map ((0 : X ⟶ X) ×ₘ g) = 0 := by
  rw [← T.exteriorHomEquiv_tmul,TensorProduct.zero_tmul,map_zero]

theorem map_zero_right {X : C} (f : X ⟶ X) : (J).map (f ×ₘ (0 : X ⟶ X)) = 0 := by
  rw [← T.exteriorHomEquiv_tmul,TensorProduct.tmul_zero,map_zero]

variable [T.tensor.obj.Monoidal] (Y : Center C)
local notation "Z" => T.centerExterior.obj (Y,Y)

theorem external_move {U V : C} {a b c d : Y.1 ⟶ Y.1}
    (l : a ▷ U ≫ (Y.2.β U).hom = (Y.2.β U).hom ≫ U ◁ c)
    (r : b ▷ V ≫ (Y.2.β V).hom = (Y.2.β V).hom ≫ V ◁ d) :
    (J).map (a ×ₘ b) ▷ (J).obj (U,V) ≫ ((Z).2.β ((J).obj (U,V))).hom =
    ((Z).2.β ((J).obj (U,V))).hom ≫ (J).obj (U,V) ◁ (J).map (c ×ₘ d) := by
  have w : (a ×ₘ b) ▷ (U,V) ≫ ((Y.2.β U).hom ×ₘ (Y.2.β V).hom) =
      ((Y.2.β U).hom ×ₘ (Y.2.β V).hom) ≫ (U,V) ◁ (c ×ₘ d) := Prod.ext l r
  rw [T.centerExterior_crossing,μ_natural_left_assoc,Category.assoc,Category.assoc,
    δ_natural_right,← (J).map_comp_assoc,w,(J).map_comp,Category.assoc]

theorem external_eigen (a b c d : Y.1 ⟶ Y.1) (l r : k)
    (x : (a ⊗ₘ c) ≫ (Y.2.β Y.1).hom ≫ (Y.2.β Y.1).hom = l • (a ⊗ₘ c))
    (y : (b ⊗ₘ d) ≫ (Y.2.β Y.1).hom ≫ (Y.2.β Y.1).hom = r • (b ⊗ₘ d)) :
    ((J).map (a ×ₘ b) ⊗ₘ (J).map (c ×ₘ d)) ≫ ((Z).2.β (Z).1).hom ≫ ((Z).2.β (Z).1).hom =
      (l*r) • ((J).map (a ×ₘ b) ⊗ₘ (J).map (c ×ₘ d)) := by
  let t := (Y.2.β Y.1).hom
  have w : ((a ×ₘ b) ⊗ₘ (c ×ₘ d)) ≫ (t ×ₘ t) ≫ (t ×ₘ t) =
      (l • (a ⊗ₘ c)) ×ₘ (r • (b ⊗ₘ d)) := Prod.ext x y
  have cross := T.centerExterior_crossing (Y,Y) (Y.1,Y.1)
  erw [cross,Category.assoc,Category.assoc,δ_μ_assoc,μ_natural_assoc,
    ← (J).map_comp_assoc,← (J).map_comp_assoc,Category.assoc,w,map_scalars,Linear.smul_comp,
    Linear.comp_smul]
  change (l*r) • (μ (J) _ _ ≫ (J).map ((a ×ₘ b) ⊗ₘ (c ×ₘ d)) ≫ δ (J) _ _) = _
  rw [← μ_natural_assoc,μ_δ,Category.comp_id]

end CatLib.DiagonalBraid
