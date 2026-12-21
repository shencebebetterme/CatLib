/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:37:35 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Total
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.TensorCategory.Unitary.Modular
public import CatLib.TensorCategory.Unitary.StandardDuality

/-! # Unitarity of the corrected associator -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [UnitaryBraidedFusionCategory C] {f : C} {hf : IsFermion f}
variable (nd : IsMugerNondegenerate C)
open DeligneTensorProduct
set_option synthInstance.maxSize 4096

open UnitaryMonoidalCategory DaggerCategory

namespace Piece
local notation "P" => Piece hf

instance daggerCategory : DaggerCategory P where
  dagger g := lift (dagger (hom g))
  dagger_id X := ext (dagger_id X.obj)
  dagger_comp g h := ext (dagger_comp (hom g) (hom h))
  dagger_dagger g := ext (dagger_dagger (hom g))

instance daggerLinear : DaggerLinear P where
  add g h := ext (CStarCategory.dagger_add (hom g) (hom h))
  smul z g := ext (CStarCategory.dagger_smul z (hom g))

@[simp] theorem hom_dagger {X Y : P} (g : X ⟶ Y) : hom (dagger g) = dagger (hom g) := rfl

theorem pair_dagger {X Y U V : P} (g : X ⟶ U) (k : Y ⟶ V) :
    dagger (g ⊗ₘ k) = dagger g ⊗ₘ dagger k := by
  have dz : ∀ X Y : P, dagger (0 : X ⟶ Y) = 0 := fun X Y => map_zero (daggerMap X Y)
  by_cases a : X.odd = U.odd
  · by_cases b : Y.odd = V.odd
    · obtain ⟨i,X,p⟩ := X
      obtain ⟨j,Y,q⟩ := Y
      obtain ⟨r,U,s⟩ := U
      obtain ⟨t,V,u⟩ := V
      dsimp only at a b
      subst r t
      apply ext
      rw [hom_dagger,on,on,hom_dagger,hom_dagger]
      cases i <;> cases j <;> simp only [pair,dagger_whiskerLeft,tensor_dagger]
    · rw [off b k,pair_zero,dz,dz,pair_zero]
  rw [off a g,zero_pair,dz,dz,zero_pair]

theorem unitary_assoc (a b c : Bool) (X Y Z : C) :
    IsUnitaryIso (assoc f (-printed) a b c X Y Z) := by
  have α (A B D : C) : dagger (α_ A B D).hom = (α_ A B D).inv := associator_unitary _ _ _
  have α' (A B D : C) : dagger (α_ A B D).inv = (α_ A B D).hom :=
    (associator_unitary A B D).symm
  have β : dagger (β_ f X).hom = (β_ f X).inv :=
    UnitaryBraidedFusionCategory.braiding_unitary _ _
  have h : star ((-printed : ℂˣ) : ℂ) = ((↑((-printed : ℂˣ)⁻¹)) : ℂ) := by
    apply mul_right_cancel₀ (-printed).ne_zero
    simp [printed,Complex.I_mul_I]
  cases a <;> cases b <;> cases c <;>
    simp only [IsUnitaryIso,assoc,scale,reassociate,slide,Iso.trans_hom,Iso.trans_inv,
      Iso.symm_hom,Iso.symm_inv,whiskerLeftIso_hom,whiskerLeftIso_inv,whiskerRightIso_hom,
      whiskerRightIso_inv,dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
      CStarCategory.dagger_smul,α,α',β,h]

instance unitary : UnitaryMonoidalCategory P where
  tensor_dagger := pair_dagger
  associator_unitary X Y Z := ext (unitary_assoc X.odd Y.odd Z.odd X.obj Y.obj Z.obj)
  leftUnitor_unitary X := ext (leftUnitor_unitary X.obj)
  rightUnitor_unitary X := by
    obtain ⟨i,X,p⟩ := X
    cases i <;> exact ext (rightUnitor_unitary X)

end Piece
end CatLib.Fermionic.Zest