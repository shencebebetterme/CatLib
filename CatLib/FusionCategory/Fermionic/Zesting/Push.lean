/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:56:08 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Lift
public import CatLib.FusionCategory.Fermionic.Zesting.Total
public import CatLib.FusionCategory.Center.IdentityAutTransport

/-! # Transporting the homogeneous category along equivalences of marked categories -/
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
  (hf : IsFermion f) (hg : IsFermion g) {J : C ⥤ D} [J.Braided] [J.Additive] [J.Linear ℂ]
  (t : g ≅ J.obj f)
set_option synthInstance.maxSize 4096

section
variable {E : Type 1} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E]
    [Preadditive E] [Linear ℂ E]
    {K : E ⥤ D} [K.Braided] [K.Linear ℂ]

theorem mono_image {U V : E} {a : ℂˣ} (h : ScalarMonodromy a U V)
    (p : g ≅ K.obj U) : ScalarMonodromy a g (K.obj V) := by
  have m : ScalarMonodromy a (K.obj U) (K.obj V) := by
    unfold ScalarMonodromy
    apply (cancel_mono (μ K U V)).mp
    rw [← μ_map_doubleBraiding,h,K.map_smul,K.map_id,Linear.comp_smul,
      Linear.smul_comp,Category.id_comp,Category.comp_id]
  exact (m.symm.of_mono_right p.hom).symm

end

def push : Piece hf ⥤ Piece hg where
  obj X := ⟨X.odd,J.obj X.obj,mono_image X.degree t⟩
  map l := Piece.lift (J.map (Piece.hom l))
  map_id _ := Piece.ext (J.map_id _)
  map_comp _ _ := Piece.ext (J.map_comp _ _)

instance : (push hf hg t).Additive where
  map_add := Piece.ext J.map_add

instance : (push hf hg t).Linear ℂ where
  map_smul _ k := Piece.ext (J.map_smul k _)

def pushFF (ff : J.FullyFaithful) : (push hf hg t).FullyFaithful where
  preimage l := Piece.lift (ff.preimage (Piece.hom l))
  map_preimage _ := Piece.ext (ff.map_preimage _)
  preimage_map _ := Piece.ext (ff.preimage_map _)

instance [J.IsEquivalence] : (push hf hg t).EssSurj where
  mem_essImage Y := by
    let X := J.objPreimage Y.obj
    let e : J.obj X ≅ Y.obj := J.objObjPreimageIso Y.obj
    have h : ScalarMonodromy (sign Y.odd) (J.obj f) (J.obj X) :=
      ((Y.degree.of_mono_right e.hom).symm.of_mono_right t.inv).symm
    have m : ScalarMonodromy (sign Y.odd) f X := by
      unfold ScalarMonodromy
      apply J.map_injective
      rw [← cancel_epi (μ J f X),μ_map_doubleBraiding,h,J.map_smul,J.map_id,
        Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]
    exact ⟨⟨Y.odd,X,m⟩,⟨Piece.iso e⟩⟩

def pushTensor (X Y : Piece hf) : (push hf hg t).obj X ⊗ (push hf hg t).obj Y ≅
    (push hf hg t).obj (X ⊗ Y) :=
  Piece.iso (liftTensor t (Iso.refl (J.obj X.obj)) (Iso.refl (J.obj Y.obj)) X.odd Y.odd)

theorem push_natural {X Y X' Y' : Piece hf} (l : X ⟶ X') (m : Y ⟶ Y') :
    ((push hf hg t).map l ⊗ₘ (push hf hg t).map m) ≫ (pushTensor hf hg t X' Y').hom =
    (pushTensor hf hg t X Y).hom ≫ (push hf hg t).map (l ⊗ₘ m) := by
  by_cases a : X.odd = X'.odd
  · by_cases b : Y.odd = Y'.odd
    · obtain ⟨x,X,p⟩ := X
      obtain ⟨y,Y,q⟩ := Y
      obtain ⟨u,X',r⟩ := X'
      obtain ⟨v,Y',s⟩ := Y'
      dsimp only at a b
      subst u v
      apply Piece.ext
      rw [Piece.hom_comp,Piece.hom_comp]
      erw [Piece.on]
      change _ = _ ≫ J.map (Piece.hom (l ⊗ₘ m))
      rw [Piece.on]
      exact lift_pair t (Iso.refl (J.obj X)) (Iso.refl (J.obj Y))
        (x' := Iso.refl (J.obj X')) (y' := Iso.refl (J.obj Y'))
        (l := Piece.hom l) (m := Piece.hom m)
        (u := J.map (Piece.hom l)) (v := J.map (Piece.hom m))
        (by simp [Commutes]) (by simp [Commutes]) x y
    · simp [Piece.off b m]
  simp [Piece.off a l]

end CatLib.Fermionic.Zest
