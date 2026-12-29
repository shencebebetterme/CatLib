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
variable {C : Type 1} [Category.{0} C] [UnitaryBraidedFusionCategory C] {f : C}
    {L : C → Prop} {hf : L f}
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

variable [Gluing L]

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

private theorem star_fourth (z : ℂ) (h : (z*z)*(z*z) = 1) : star z * z = 1 := by
  rw [← sq,← sq] at h
  rcases sq_eq_one_iff.mp h with u|u
  · rcases sq_eq_one_iff.mp u with rfl|rfl <;> simp
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (u.trans Complex.I_sq.symm) with rfl|rfl <;>
      simp [Complex.I_mul_I]

theorem unitary_weight (hf : L f) :
    star ((Gluing.weight L : ℂˣ) : ℂ) = ((↑((Gluing.weight L)⁻¹)) : ℂ) := by
  let := Gluing.simple hf
  let := (Gluing.invertible hf).isEquivalence_tensorLeft
  let : Simple (f ⊗ f) := simple_obj (tensorLeft f) f
  apply mul_right_cancel₀ (Gluing.weight L).ne_zero
  rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  apply star_fourth
  apply smul_left_injective ℂ (id_nonzero (f ⊗ f))
  have h := ScalarMonodromy.one_iff.mp (Gluing.neutral hf)
  change (β_ f f).hom ≫ (β_ f f).hom = 𝟙 _ at h
  rw [Gluing.crossing hf,Linear.smul_comp,Category.id_comp,smul_smul] at h
  exact h.trans (one_smul ℂ _).symm

theorem unitary_assoc (hf : L f) (a b c : Bool) (X Y Z : C) :
    IsUnitaryIso (assoc f (Gluing.weight L) a b c X Y Z) := by
  have α (A B D : C) : dagger (α_ A B D).hom = (α_ A B D).inv := associator_unitary _ _ _
  have α' (A B D : C) : dagger (α_ A B D).inv = (α_ A B D).hom :=
    (associator_unitary A B D).symm
  have β : dagger (β_ f X).hom = (β_ f X).inv :=
    UnitaryBraidedFusionCategory.braiding_unitary _ _
  have h := unitary_weight hf
  cases a <;> cases b <;> cases c <;>
    simp only [IsUnitaryIso,assoc,scale,reassociate,slide,Iso.trans_hom,Iso.trans_inv,
      Iso.symm_hom,Iso.symm_inv,whiskerLeftIso_hom,whiskerLeftIso_inv,whiskerRightIso_hom,
      whiskerRightIso_inv,dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
      CStarCategory.dagger_smul,α,α',β,h]

instance unitary : UnitaryMonoidalCategory P where
  tensor_dagger := pair_dagger
  associator_unitary X Y Z := ext (unitary_assoc hf X.odd Y.odd Z.odd X.obj Y.obj Z.obj)
  leftUnitor_unitary X := ext (leftUnitor_unitary X.obj)
  rightUnitor_unitary X := by
    obtain ⟨i,X,p⟩ := X
    cases i <;> exact ext (rightUnitor_unitary X)

end Piece
end CatLib.Fermionic.Zest
