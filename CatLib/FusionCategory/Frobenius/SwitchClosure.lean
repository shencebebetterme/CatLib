/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:59:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TracePairing
public import CatLib.FusionCategory.Frobenius.PartialClosure

/-! # Moving a pivotal partial trace through a crossing

Close the remaining strand against an arbitrary test morphism. The two
full traces coincide by cyclicity and sphericity. Nondegeneracy for
rectangular Hom spaces follows from the endomorphism pairing on X ⊕ Y.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

open scoped MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts

omit [BraidedCategory C] in
theorem trace_ext (p : PivotalStructure C) {f g : X ⟶ Y}
    (h : ∀ a : Y ⟶ X, (p).leftTrace (a ≫ f) = (p).leftTrace (a ≫ g)) : f = g := by
  let t (a : X ⟶ Y) : X ⊞ Y ⟶ X ⊞ Y := biprod.fst ≫ a ≫ biprod.inr
  have eq : t f = t g := by
    apply (tracePairingEquiv ℂ p (X ⊞ Y)).injective
    ext a
    change quantumDimension ℂ ((a ≫ t f) ≫ (p.iso.app _).hom) =
      quantumDimension ℂ ((a ≫ t g) ≫ (p.iso.app _).hom)
    apply congrArg (TensorCategory.unitEndEquiv C ℂ).symm
    apply End.ext
    change (p).leftTrace (a ≫ t f) = (p).leftTrace (a ≫ t g)
    simp only [t,PivotalStructure.leftTrace,← Category.assoc]
    rw [pivotalEndTrace_cyclic _ _ biprod.inr,pivotalEndTrace_cyclic _ _ biprod.inr]
    simpa only [Category.assoc] using h (biprod.inr ≫ a ≫ biprod.fst)
  simpa [t] using congrArg (fun a => biprod.inl ≫ a ≫ biprod.snd) eq

def front (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C) (f : X ⊗ Y ⟶ X ⊗ Z) : Y ⟶ Z :=
  𝟙 Y ⊗≫ u ▷ Y ⊗≫ D ◁ f ⊗≫ v ▷ Z ⊗≫ 𝟙 Z

omit [BraidedCategory C] in
theorem front_pre (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C) (a : E ⟶ Y)
    (f : X ⊗ Y ⟶ X ⊗ Z) :
    front u v (X ◁ a ≫ f) = a ≫ front u v f := by
  calc
    _ = 𝟙 E ⊗≫ (u ▷ E ≫ (D ⊗ X) ◁ a) ⊗≫ D ◁ f ⊗≫ v ▷ Z ⊗≫ 𝟙 Z := by
      unfold front
      monoidal
    _ = _ := by rw [← whisker_exchange]; unfold front; monoidal

local notation "p" => r.toBraidingTwist.toPivotal

theorem front_trace (f : X ⊗ Y ⟶ X ⊗ Y) :
    (p).leftTrace f = (p).leftTrace (front (rotationCup p X) (ε_ X (Xᘁ)) f) := by
  have h : (p).leftTrace f =
      (p).leftTrace (partialTraceRight (η_ Y (Yᘁ)) (bidualCap ((p).iso.app Y)) f) :=
    (pivotalTrace_close_right p f).trans (leftQuantumTrace_eq_closure ((p).iso.app X) _).symm
  rw [h,r.isTraceSpherical]
  exact (partialTrace_interchange (rotationCup p X) (ε_ X (Xᘁ)) (η_ Y (Yᘁ))
    (bidualCap ((p).iso.app Y)) f).trans (leftQuantumTrace_eq_closure ((p).iso.app Y) _).symm

theorem switch (f : X ⊗ Y ⟶ X ⊗ Z) :
    close r ((β_ Y X).hom ≫ f ≫ (β_ Z X).inv) =
      front (rotationCup p X) (ε_ X (Xᘁ)) f := by
  apply trace_ext p
  intro a
  rw [← close_pre,← front_pre,← front_trace]
  have ht (g : Z ⊗ X ⟶ Z ⊗ X) : (p).leftTrace g = (p).leftTrace (close r g) :=
    congrArg End.asHom (trace_partial_right p g)
  rw [← ht]
  rw [braiding_naturality_left_assoc]
  simp only [PivotalStructure.leftTrace,← Category.assoc]
  rw [pivotalEndTrace_cyclic _ _ (β_ Z X).inv]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

end CatLib.Frobenius.Alexander
