/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:26:26 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Monoidal

/-! # The braiding with odd-odd phase exp(πi/4) -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}

variable {hf : IsFermion f}
namespace Piece
local notation "P" => Piece hf


def braid (X Y : P) : X ⊗ Y ≅ Y ⊗ X :=
  iso (crossing f phase X.odd Y.odd X.obj Y.obj)

theorem natural_braid {X Y U V : P} (x : X ⟶ U) (y : Y ⟶ V) :
    (x ⊗ₘ y) ≫ (braid U V).hom = (braid X Y).hom ≫ (y ⊗ₘ x) := by
  by_cases a : X.odd = U.odd
  · by_cases b : Y.odd = V.odd
    · obtain ⟨i,U,p⟩ := U
      obtain ⟨j,V,q⟩ := V
      dsimp only at a b
      subst i j
      apply ext
      rw [hom_comp,hom_comp,hom_map x y rfl rfl,hom_map y x rfl rfl,
        eqToHom_refl,Category.comp_id]
      simp only [eqToHom_refl,Category.comp_id]
      exact natural_crossing f phase (hom x) (hom y) X.odd Y.odd
    · rw [off b y,pair_zero,zero_pair,zero_comp,comp_zero]
  rw [off a x,pair_zero,zero_pair,zero_comp,comp_zero]

instance braided : BraidedCategory P where
  braiding := braid
  braiding_naturality_right X Y Z g := natural_braid (𝟙 X) g
  braiding_naturality_left g Z := natural_braid g (𝟙 Z)
  hexagon_forward X Y Z := by
    apply ext
    rw [← tensorHom_id,← id_tensorHom,hom_comp,hom_comp,hom_comp,hom_comp,
      hom_map (braid X Y).hom (𝟙 Z) (Bool.xor_comm X.odd Y.odd) rfl,
      hom_map (𝟙 Y) (braid X Z).hom rfl (Bool.xor_comm X.odd Z.odd),Category.assoc]
    exact forward f (-printed) phase corrected_sq phase_relation X.odd Y.odd Z.odd X.obj Y.obj Z.obj X.degree
  hexagon_reverse X Y Z := by
    apply ext
    rw [← tensorHom_id,← id_tensorHom,hom_comp,hom_comp,hom_comp,hom_comp,
      hom_map (𝟙 X) (braid Y Z).hom rfl (Bool.xor_comm Y.odd Z.odd),
      hom_map (braid X Z).hom (𝟙 Y) (Bool.xor_comm X.odd Z.odd) rfl,Category.assoc]
    exact reverse f (-printed) phase phase_relation corrected_sq X.odd Y.odd Z.odd X.obj Y.obj Z.obj

end Piece
end CatLib.Fermionic.Zest