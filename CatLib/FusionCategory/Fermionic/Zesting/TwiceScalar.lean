/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:15:56 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Twice

/-! # The scalar comparison for two successive zestings -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Functor.Monoidal Functor.LaxMonoidal
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D] {f : C} {g : D}
  {hf : IsFermion f} (hg : IsFermion g) {J : Piece hf ⥤ D} [J.Braided] [J.Additive] [J.Linear ℂ]
  (t : g ≅ J.obj (line hf))
set_option synthInstance.maxSize 4096
namespace Plain
local notation "P" => Plain hf
local notation "K" => twice hg t
variable (e : f ⊗ f ≅ 𝟙_ C)

theorem first_comp (a b : Bool) {X Y Z : D} (u : X ⟶ Y) (v : Y ⟶ Z) (W : D) :
    pair g a b (u ≫ v) (𝟙 W) = pair g a b u (𝟙 W) ≫ pair g a b v (𝟙 W) := by
  cases a <;> cases b <;> simp [pair,comp_whiskerRight]

theorem second_comp (a b : Bool) (W : D) {X Y Z : D} (u : X ⟶ Y) (v : Y ⟶ Z) :
    pair g a b (𝟙 W) (u ≫ v) = pair g a b (𝟙 W) u ≫ pair g a b (𝟙 W) v := by
  cases a <;> cases b <;> simp [pair,whiskerLeft_comp]

omit [J.Additive] in
theorem twice_map {X Y : P} (u : X ⟶ Y) : Piece.hom ((K).map u) = J.map (read u) := rfl

omit [J.Additive] in
theorem twice_assoc (X Y Z : P) :
    (twiceIso hg t e X Y).hom ▷ (K).obj Z ≫ (twiceIso hg t e (X ⊗ Y) Z).hom ≫
      (K).map (α_ X Y Z).hom =
    coeff (-1) (X.odd && Y.odd && Z.odd) •
      ((α_ ((K).obj X) ((K).obj Y) ((K).obj Z)).hom ≫
        (K).obj X ◁ (twiceIso hg t e Y Z).hom ≫ (twiceIso hg t e X (Y ⊗ Z)).hom) := by
  apply Piece.ext
  simp only [hom_smul,Piece.hom_comp,← tensorHom_id,← id_tensorHom]
  erw [Piece.on,Piece.on]
  simp only [twiceIso,hom_iso,Iso.trans_hom,Functor.mapIso_hom,twice_map,Plain.plain_odd,
    Piece.hom_id,Piece.hom_assoc]
  have r := liftAt_pair t (X.odd ^^ Y.odd) Z.odd (cancel e X Y).hom (𝟙 Z.piece)
  have s := liftAt_pair t X.odd (Y.odd ^^ Z.odd) (𝟙 X.piece) (cancel e Y Z).hom
  rw [J.map_id] at r s
  erw [first_comp,second_comp]
  simp only [Category.assoc]
  erw [reassoc_of% r,reassoc_of% s]
  simp only [← J.map_comp,cancel_assoc,J.map_smul,Linear.comp_smul]
  erw [J.map_comp,raw_assoc_assoc t X.odd Y.odd Z.odd X.piece Y.piece Z.piece]
  rfl

def twiceScalar : Scalar (K) Plain.odd (-1) (-Complex.I) where
  ε := Piece.iso (εIso J)
  μ := twiceIso hg t e
  nat := twice_nat hg t e
  assoc := twice_assoc hg t e
  braid := twice_braid hg t e
  left X := by
    apply Piece.ext
    simp only [Piece.hom_comp,← tensorHom_id]
    erw [Piece.on]
    have h := Functor.LaxMonoidal.left_unitality J X.piece
    rw [← tensorHom_id,← Category.id_comp (μ J _ _),← id_tensorHom_id] at h
    obtain ⟨a,X,p⟩ := X
    cases a <;> change _ = _ ≫ ((_ ≫ _) ≫ J.map (𝟙 _)) ≫ _ <;>
      rw [J.map_id,Category.comp_id] <;> exact h
  right X := by
    apply Piece.ext
    simp only [Piece.hom_comp,← id_tensorHom]
    erw [Piece.on]
    have h := Functor.LaxMonoidal.right_unitality J X.piece
    rw [← id_tensorHom,← Category.id_comp (μ J _ _),← id_tensorHom_id] at h
    obtain ⟨a,X,p⟩ := X
    cases a <;> change _ = _ ≫ ((_ ≫ _) ≫ J.map (𝟙 _)) ≫ _ <;>
      rw [J.map_id,Category.comp_id] <;> exact h

end Plain
end CatLib.Fermionic.Zest