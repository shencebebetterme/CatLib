/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:02:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwistTranslation

/-! # Tensor compatibility of the change of marking -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

private theorem tensor_square {M : Type*} [Category* M] [MonoidalCategory M]
    (L N R : M ⥤ M) {v w X Y Z X' Y' Z' : M}
    (d : v ⟶ w) (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (x : X ⊗ Y ⟶ Z) (y : X' ⊗ Y' ⟶ Z')
    (i : N.obj v ≅ Y) (j : N.obj w ≅ Y') (l : R.obj v ≅ Z) (m : R.obj w ≅ Z')
    (a : L.obj (N.obj v) ⟶ R.obj v) (b : L.obj (N.obj w) ⟶ R.obj w)
    (u : L.obj Y ≅ X ⊗ Y) (t : L.obj Y ⟶ X' ⊗ Y) (s : L.obj Y' ⟶ X' ⊗ Y')
    (hf : u.hom ≫ f ▷ Y = t) (hg : i.hom ≫ g = N.map d ≫ j.hom)
    (hh : l.hom ≫ h = R.map d ≫ m.hom) (hs : L.map g ≫ s = t ≫ X' ◁ g)
    (hx : u.hom ≫ x = L.map i.inv ≫ a ≫ l.hom)
    (hy : s ≫ y = L.map j.inv ≫ b ≫ m.hom)
    (hn : L.map (N.map d) ≫ b = a ≫ R.map d) :
    (f ⊗ₘ g) ≫ y = x ≫ h := by
  have e : g ≫ j.inv = i.inv ≫ N.map d := by
    rw [Iso.eq_inv_comp,← Category.assoc,hg,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  apply (cancel_epi u.hom).mp
  rw [MonoidalCategory.tensorHom_def,Category.assoc (f ▷ Y),reassoc_of% hf,← reassoc_of% hs,
    hy,← L.map_comp_assoc,e,L.map_comp,Category.assoc,reassoc_of% hn,reassoc_of% hx,hh]

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    {P : PicardMultiplication k G C} (a : P.CoherentReassociation)
    (b : P.CoherentReassociation)

local notation "A" => a.pieces
local notation "B" => b.pieces
local notation "U" => 𝟙_ (A)
local notation "W" => 𝟙_ (B)
local notation "J" => CoherentReassociation.marking a
local notation "K" => CoherentReassociation.marking b
variable (p : a.UnitsAgree b)
local notation "δ" => CoherentReassociation.unitChange a b
local notation "i" => CoherentReassociation.markChange a b

include p

theorem markChange_tensor (T S : C) :
    ((i).hom.app T ⊗ₘ (i).hom.app S) ≫ μ (K) T S = μ (J) T S ≫ (i).hom.app (T ⊗ S) := by
  let L : A ⥤ A := P.translateLeft T
  exact tensor_square L (P.translateLeft S) (P.translateLeft (T ⊗ S)) (δ).hom
    ((i).hom.app T) ((i).hom.app S) ((i).hom.app (T ⊗ S)) (μ (J) T S) (μ (K) T S)
    (a.unitMark S) (b.unitMark S) (a.unitMark (T ⊗ S)) (b.unitMark (T ⊗ S))
    (P.leftActComp T S (U)) (P.leftActComp T S (W))
    (a.left T ((J).obj S)) (b.left T ((J).obj S)).hom (b.left T ((K).obj S)).hom
    (a.left_markChange b p T ((J).obj S)) (a.unitMark_change b S)
    (a.unitMark_change b (T ⊗ S)) ((b.unitMove T).leftIso_natural _ ((i).hom.app S))
    (a.left_mark T S) (b.left_mark T S) (P.leftActComp_natural T S (δ).hom)

end CatLib.PicardMultiplication.CoherentReassociation
