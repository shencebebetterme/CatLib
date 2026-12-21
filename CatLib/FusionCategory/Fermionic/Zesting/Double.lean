/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:11:47 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Cancellation
public import CatLib.FusionCategory.Fermionic.Zesting.Scalar

/-! # The tensorator cancelling the two fermions in a double zest -/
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

def read {X Y : P} (u : X ⟶ Y) : X.piece ⟶ Y.piece := Piece.lift (hom u)

def cancel (X Y : P) :
    tensor (l) X.odd Y.odd X.piece Y.piece ≅ (X ⊗ Y).piece := by
  obtain ⟨a,X,p⟩ := X
  obtain ⟨b,Y,q⟩ := Y
  cases a <;> cases b
  · exact Piece.iso (Iso.refl _)
  · exact Piece.iso (Iso.refl _)
  · exact Piece.iso (Iso.refl _)
  exact Piece.iso (contract e (X ⊗ Y))

theorem cancel_nat {X Y U V : P} (u : X ⟶ U) (v : Y ⟶ V)
    (a : X.odd = U.odd) (b : Y.odd = V.odd) :
    pair (l) X.odd Y.odd (read u) (read v) ≫
      eqToHom (congrArg₂ (fun i j => tensor (l) i j U.piece V.piece) a b) ≫
      (cancel e U V).hom = (cancel e X Y).hom ≫ read (u ⊗ₘ v) := by
  obtain ⟨x,X,p⟩ := X
  obtain ⟨y,Y,q⟩ := Y
  obtain ⟨r,U,s⟩ := U
  obtain ⟨t,V,w⟩ := V
  dsimp only at a b
  subst r t
  rw [eqToHom_refl,Category.id_comp]
  cases x <;> cases y <;> apply Piece.ext <;>
    simp only [piece,pair,← id_tensorHom,Piece.hom_comp] <;>
    repeat erw [Piece.on]
  any_goals exact (Category.comp_id _).trans (Category.id_comp _).symm
  change (𝟙 f ⊗ₘ f ◁ (hom u ⊗ₘ hom v)) ≫ (contract e (U ⊗ V)).hom =
    (contract e (X ⊗ Y)).hom ≫ (hom u ⊗ₘ hom v)
  rw [id_tensorHom,contract_natural]

theorem cancel_braid (X Y : P) :
    (cancel e X Y).hom ≫ read (β_ X Y).hom = coeff (-Complex.I) (X.odd && Y.odd) •
      ((crossing (l) phase X.odd Y.odd X.piece Y.piece).hom ≫ (cancel e Y X).hom) := by
  obtain ⟨a,X,p⟩ := X
  obtain ⟨b,Y,q⟩ := Y
  cases a <;> cases b
  all_goals apply Piece.ext
  any_goals exact (Category.id_comp (β_ X Y).hom).trans (((one_smul ℂ _).trans (Category.comp_id _)).symm)
  change (contract e _).hom ≫ (β_ X Y).hom = (-Complex.I) •
    (Piece.hom ((phase : ℂ) • ((l) ◁ (β_ (piece (hf := hf) ⟨true,X,p⟩)
      (piece (hf := hf) ⟨true,Y,q⟩)).hom)) ≫ (contract e _).hom)
  rw [← contract_natural,← id_tensorHom (l)]
  change _ = (-Complex.I) • (((phase : ℂ) • Piece.hom (_ ⊗ₘ _)) ≫ _)
  erw [Piece.on]
  change _ = (-Complex.I) • (((phase : ℂ) • (𝟙 f ⊗ₘ (phase : ℂ) • (f ◁ (β_ X Y).hom))) ≫ _)
  rw [id_tensorHom,MonoidalLinear.whiskerLeft_smul,smul_smul,phase_sq,Linear.smul_comp,
    smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  rfl

end Plain
end CatLib.Fermionic.Zest