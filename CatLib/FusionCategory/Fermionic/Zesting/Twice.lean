/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:15:10 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.DoubleAssoc
public import CatLib.FusionCategory.Fermionic.Zesting.PushBraided

/-! # The comparison with the twice-zested category -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open TransportSquare (Commutes)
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


theorem degree_piece (X : P) : ScalarMonodromy (sign X.odd) (line hf) X.piece := by
  obtain ⟨a,X,p⟩ := X
  cases a <;> exact Piece.ext p

def twice : Plain hf ⥤ Piece hg where
  obj X := ⟨X.odd,J.obj X.piece,mono_image (degree_piece X) t⟩
  map u := Piece.lift (J.map (read u))
  map_id X := Piece.ext (J.map_id X.piece)
  map_comp u v := Piece.ext (J.map_comp (read u) (read v))

local notation "K" => twice hg t
instance : (K).Additive where
  map_add {_ _ u v} := Piece.ext (J.map_add (f := read u) (g := read v))

instance : (K).Linear ℂ where
  map_smul u z := Piece.ext (J.map_smul z (read u))

def twiceFF (j : J.FullyFaithful) : (K).FullyFaithful where
  preimage u := lift (Piece.hom (j.preimage (Piece.hom u)))
  map_preimage u := Piece.ext (j.map_preimage (Piece.hom u))
  preimage_map u := ext (congrArg Piece.hom (j.preimage_map (read u)))

variable (e : f ⊗ f ≅ 𝟙_ C)

def twiceIso (X Y : P) : (K).obj X ⊗ (K).obj Y ≅ (K).obj (X ⊗ Y) :=
  Piece.iso (liftAt t X.odd Y.odd X.piece Y.piece ≪≫ J.mapIso (cancel e X Y))

theorem twice_nat {X Y U V : P} (u : X ⟶ U) (v : Y ⟶ V) :
    ((K).map u ⊗ₘ (K).map v) ≫ (twiceIso hg t e U V).hom =
      (twiceIso hg t e X Y).hom ≫ (K).map (u ⊗ₘ v) := by
  by_cases a : X.odd = U.odd
  · by_cases b : Y.odd = V.odd
    · obtain ⟨x,X,p⟩ := X
      obtain ⟨y,Y,q⟩ := Y
      obtain ⟨r,U,s⟩ := U
      obtain ⟨w,V,z⟩ := V
      dsimp only at a b
      subst r w
      have m := cancel_nat e u v rfl rfl
      rw [eqToHom_refl,Category.id_comp] at m
      apply Piece.ext
      rw [Piece.hom_comp,Piece.hom_comp]
      erw [Piece.on]
      simp only [twiceIso,hom_iso,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
      erw [liftAt_pair_assoc t x y (read u) (read v)]
      rw [← J.map_comp,m,J.map_comp]
      rfl
    · simp [off b v]
  simp [off a u]

omit [J.Additive] in
theorem twice_braid (X Y : P) :
    (twiceIso hg t e X Y).hom ≫ (K).map (β_ X Y).hom =
      coeff (-Complex.I) (X.odd && Y.odd) •
        ((β_ ((K).obj X) ((K).obj Y)).hom ≫ (twiceIso hg t e Y X).hom) := by
  apply Piece.ext
  simp only [hom_smul,Piece.hom_comp,twiceIso,hom_iso,Iso.trans_hom,
    Functor.mapIso_hom,Category.assoc]
  change _ ≫ J.map _ ≫ J.map (read (β_ X Y).hom) = _ •
    ((crossing g phase X.odd Y.odd (J.obj X.piece) (J.obj Y.piece)).hom ≫ _)
  rw [← J.map_comp,cancel_braid,J.map_smul,Linear.comp_smul,J.map_comp,← Category.assoc]
  have h := lift_crossing t (Iso.refl (J.obj X.piece)) (Iso.refl (J.obj Y.piece)) phase X.odd Y.odd
  unfold Commutes at h
  erw [← h,Category.assoc]
  rfl

end Plain
end CatLib.Fermionic.Zest
