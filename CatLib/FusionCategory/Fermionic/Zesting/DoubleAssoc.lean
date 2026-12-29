/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:12:58 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Double

/-! # A double zest leaves the sign on triples of odd objects -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] {f : C} {hf : IsFermion f}
namespace Plain
local notation "P" => Plain hf
local notation "l" => line hf
variable (e : f ⊗ f ≅ 𝟙_ C)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem hom_smul {X Y : Piece hf} (a : ℂ) (g : X ⟶ Y) :
    Piece.hom (a • g) = a • Piece.hom g := rfl

theorem plain_obj (X Y : P) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl
theorem plain_odd (X Y : P) : (X ⊗ Y).odd = (X.odd ^^ Y.odd) := rfl
theorem piece_obj (X Y : Piece hf) : (X ⊗ Y).obj = tensor f X.odd Y.odd X.obj Y.obj := rfl
theorem piece_odd (X Y : Piece hf) : (X ⊗ Y).odd = (X.odd ^^ Y.odd) := rfl
theorem read_assoc (X Y Z : P) : Piece.hom (read (α_ X Y Z).hom) = (α_ X.obj Y.obj Z.obj).hom := rfl
theorem hom_iso {X Y : Piece hf} (k : X.obj ≅ Y.obj) :
    Piece.hom (Piece.iso (X := X) (Y := Y) k).hom = k.hom := rfl

set_option linter.unusedSimpArgs false in
theorem cancel_assoc (X Y Z : P) :
    pair (l) (X.odd ^^ Y.odd) Z.odd (cancel e X Y).hom (𝟙 Z.piece) ≫
      (cancel e (X ⊗ Y) Z).hom ≫ read (α_ X Y Z).hom =
    coeff (-1) (X.odd && Y.odd && Z.odd) •
      ((assoc (l) (-printed) X.odd Y.odd Z.odd X.piece Y.piece Z.piece).hom ≫
      pair (l) X.odd (Y.odd ^^ Z.odd) (𝟙 X.piece) (cancel e Y Z).hom ≫
      (cancel e X (Y ⊗ Z)).hom) := by
  obtain ⟨a,X,p⟩ := X
  obtain ⟨b,Y,q⟩ := Y
  obtain ⟨c,Z,r⟩ := Z
  cases a <;> cases b <;> cases c <;>
    dsimp only [z00,z01,z10,z11] <;>
    simp only [coeff, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
      Bool.false_eq_true,↓reduceIte,one_smul,pair,assoc,scale,reassociate,slide,
      Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,← id_tensorHom,
      ← tensorHom_id] <;> apply Piece.ext <;>
    simp only [hom_smul,Piece.hom_comp] <;>
    repeat erw [Piece.on]
  all_goals simp only [plain_obj,plain_odd,piece_obj,piece_odd,read_assoc,cancel,prod,hom_iso,
    show ∀ A B : P, A ⊗ B = prod A B from fun _ _ => rfl, z00,z01,z10,z11,tensor,
    Iso.refl_hom,whiskerLeft_id,id_whiskerRight,pair,Piece.hom_id,id_tensorHom_id,id_tensorHom,tensorHom_id,Category.id_comp,
    Category.comp_id,Piece.hom_assoc,Piece.hom_assoc_inv,piece,line,even,assoc,scale,reassociate,
    slide,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]

  · rw [← contract_natural,contract_left]
    simp only [whiskerLeft_comp,Category.assoc,move,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
    rfl
  · exact (contract_natural e _).symm
  · rw [contract_right]
    simp only [whiskerLeft_comp,Category.assoc,contract_natural]
  · rw [contract_right]
    simp only [MonoidalLinear.whiskerLeft_smul,Linear.comp_smul,Linear.smul_comp,smul_smul,
      show Gluing.weight (IsFermion (C := C)) = -printed from rfl,
      corrected_sq,neg_mul_neg,one_mul,one_smul,Category.assoc]
    rw [← contract_natural,contract_left]
    simp only [whiskerLeft_comp,Category.assoc,move,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
    rfl

end Plain
end CatLib.Fermionic.Zest
