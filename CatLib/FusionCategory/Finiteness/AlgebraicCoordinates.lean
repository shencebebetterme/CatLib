/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:39:04 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.AlgebraicUnitors

/-!
# Algebraic coordinates for the original multifusion category

Absorb the tensor and unit comparisons into the chosen simple frames.
Thus we work with the original tensor product, associator and unitors
throughout, including when considering tensor functors between two such
categories.
-/

@[expose] public section
noncomputable section

namespace CatLib.Semisimple.AlgebraicFrame
open CategoryTheory
variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {X Y : C} (A : AlgebraicFrame k X) (e : X ≅ Y)

/-- Push a simple decomposition along an isomorphism. -/
def transport : AlgebraicFrame k Y where
  index := A.index
  label := A.label
  ι i := A.ι i ≫ e.hom
  π i := e.inv ≫ A.π i
  total := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (A.π _) (A.ι _)]
    rw [← Preadditive.sum_comp, total, Category.id_comp, Iso.inv_hom_id]
  pairing i j := by simpa using A.pairing i j

theorem defined_transport : A.Defined (A.transport e) e.hom := by
  intro i j
  simpa [transport] using A.pairing i j

end CatLib.Semisimple.AlgebraicFrame

namespace CatLib.DavydovYetter.TensorGauge
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C]
    [MultifusionCategory k C] (g : TensorGauge C) (D : TensorFrames k C)

/-- Change the decomposition at every binary vertex. -/
def frames : TensorFrames k C :=
  fun i j => (D i j).transport (g.component i.rep j.rep).symm

/-- On arbitrary objects the change of binary frame is exactly the gauge,
by naturality with respect to the simple inclusions. -/
theorem defined_component {X Y : C} (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) :
    (A.tensor D B).Defined (A.tensor (g.frames D) B) (g.component X Y).inv := by
  have nat {X X' Y Y' : C} (f : X ⟶ X') (h : Y ⟶ Y') :
      (f ⊗ₘ h) ≫ (g.component X' Y').inv = (g.component X Y).inv ≫ (f ⊗ₘ h) := by
    have e₁ : f ▷ Y ≫ (g.component X' Y).inv = (g.component X Y).inv ≫ f ▷ Y :=
      NatTrans.congr_app (g.inv.asHom.naturality f) Y
    have e₂ : X' ◁ h ≫ (g.component X' Y').inv = (g.component X' Y).inv ≫ X' ◁ h :=
      (g.inv.asHom.app X').naturality h
    rw [MonoidalCategory.tensorHom_def, Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc]
  rintro ⟨i,j,l⟩ ⟨p,q,r⟩
  dsimp only [AlgebraicFrame.tensor, frames, AlgebraicFrame.transport, Iso.symm_inv]
  rw [← Category.assoc (g.component X Y).inv, ← nat, Category.assoc (A.π p ⊗ₘ B.π q),
    Iso.inv_hom_id_assoc]
  exact (A.tensor D B).pairing ⟨i,j,l⟩ ⟨p,q,r⟩

end CatLib.DavydovYetter.TensorGauge

namespace CatLib
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame DavydovYetter
set_option backward.isDefEq.respectTransparency false

/-- A choice of simple frames in which the given coherence maps have
algebraic entries. The compatibility holds on all objects with any simple
decompositions. -/
structure AlgebraicTensorCoordinates (k : Type*) [Field k] [CharZero k]
    (C : Type*) [Category* C] [MultifusionCategory k C] where
  binary : TensorFrames k C
  unit : AlgebraicFrame k (𝟙_ C)
  assoc {X Y Z : C} (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) (E : AlgebraicFrame k Z) :
    ((A.tensor binary B).tensor binary E).Defined (A.tensor binary (B.tensor binary E))
      (α_ X Y Z).hom
  left {X : C} (A : AlgebraicFrame k X) : (unit.tensor binary A).Defined A (λ_ X).hom
  right {X : C} (A : AlgebraicFrame k X) : (A.tensor binary unit).Defined A (ρ_ X).hom

universe u
/-- All multifusion categories in characteristic zero admit algebraic
simple frames, even when disconnected or with decomposable unit. -/
theorem MultifusionCategory.exists_algebraic_coordinates (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C] :
    Nonempty (AlgebraicTensorCoordinates k C) := by
  let A (X : C) := (AlgebraicFrame.nonempty (k := k)
    (IsMultifusionCategory.semisimple (k := k) X)).some
  let D : TensorFrames k C := fun i j => A (i.rep ⊗ j.rep)
  let H := A (𝟙_ C)
  obtain ⟨g,hg⟩ := exists_algebraic_gauge D
  obtain ⟨u,hu⟩ := exists_algebraic_unitors D H hg
  let R := g.frames D
  let U := H.transport u.symm
  refine ⟨⟨R,U,?_,?_,?_⟩⟩
  · intro X Y Z P Q T
    let L := (g.component (X ⊗ Y) Z).symm ≪≫ ((g.component X Y).symm ⊗ᵢ Iso.refl Z)
    let M := (g.component X (Y ⊗ Z)).symm ≪≫ (Iso.refl X ⊗ᵢ (g.component Y Z).symm)
    have hl : ((P.tensor D Q).tensor D T).Defined ((P.tensor R Q).tensor R T) L.hom :=
      (g.defined_component D _ _).comp ((g.defined_component D P Q).tensor R T.defined_id)
    have hm : (P.tensor D (Q.tensor D T)).Defined (P.tensor R (Q.tensor R T)) M.hom :=
      (g.defined_component D _ _).comp (P.defined_id.tensor R (g.defined_component D Q T))
    have e : g.cochain.atTriple X Y Z = L.hom ≫ (α_ X Y Z).hom ≫ M.inv := by
      simp [TensorGauge.cochain_apply, L, M]
    have h := hl.inv.comp ((hg P Q T).comp hm)
    rw [e] at h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using h
  · intro X P
    let L := (g.component (𝟙_ C) X).symm ≪≫ (u.symm ⊗ᵢ Iso.refl X)
    have hl : (H.tensor D P).Defined (U.tensor R P) L.hom :=
      (g.defined_component D _ _).comp ((H.defined_transport u.symm).tensor R P.defined_id)
    have e : (g.left u X).hom = L.hom ≫ (λ_ X).hom := by
      change (𝟭 C).map (g.left u X).hom = _
      simp only [TensorGauge.left, TensorComparison.leftUnitor, Functor.preimageIso_hom,
        Functor.map_preimage, L, Iso.trans_hom, Category.assoc]
      rfl
    have h := hl.inv.comp (hu P).1
    rwa [e, Iso.inv_hom_id_assoc] at h
  · intro X P
    let L := (g.component X (𝟙_ C)).symm ≪≫ (Iso.refl X ⊗ᵢ u.symm)
    have hl : (P.tensor D H).Defined (P.tensor R U) L.hom :=
      (g.defined_component D _ _).comp (P.defined_id.tensor R (H.defined_transport u.symm))
    have e : (g.right u X).hom = L.hom ≫ (ρ_ X).hom := by
      change (𝟭 C).map (g.right u X).hom = _
      simp only [TensorGauge.right, TensorComparison.rightUnitor, Functor.preimageIso_hom,
        Functor.map_preimage, L, Iso.trans_hom, Category.assoc]
      rfl
    have h := hl.inv.comp (hu P).2
    rwa [e, Iso.inv_hom_id_assoc] at h

end CatLib
