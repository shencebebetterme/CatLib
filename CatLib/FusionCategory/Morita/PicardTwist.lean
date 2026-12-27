/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:30:22 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardLift

/-! # Twisting the tensorators of a Picard-valued action

The negative induction class of an automorphism of a Picard module is
also the monodromy index of its boundary automorphism. Thus a two-cocycle
acts at a pair of sectors by an automorphism of their product sector.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

section
open Functor
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]
    {F H : A ⥤ B} [F.Monoidal] [H.Monoidal] (J : B ⥤ D) [J.Monoidal] [J.Full] [J.Faithful]

/-- Fully faithful strong monoidal functors detect the existence of an
isomorphism satisfying the tensor square twisted by a given endomorphism.
No coherence or cocycle hypothesis on the twist is needed. -/
theorem exists_twisted_square_iff_whiskerRight
    (t : ∀ X Y : A, F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y)) :
    (∃ i : F ≅ H, ∀ X Y, (μ F X Y ≫ t X Y) ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ H X Y) ↔
    (∃ i : F ⋙ J ≅ H ⋙ J, ∀ X Y, (μ (F ⋙ J) X Y ≫ J.map (t X Y)) ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ (H ⋙ J) X Y) := by
  have q (a : F ⟶ H) (X Y : A) :
      (μ F X Y ≫ t X Y) ≫ a.app (X ⊗ Y) = (a.app X ⊗ₘ a.app Y) ≫ μ H X Y ↔
      (μ (F ⋙ J) X Y ≫ J.map (t X Y)) ≫ (whiskerRight a J).app (X ⊗ Y) =
        ((whiskerRight a J).app X ⊗ₘ (whiskerRight a J).app Y) ≫ μ (H ⋙ J) X Y := by
    rw [← J.map_injective.eq_iff, ← cancel_epi (μ J (F.obj X) (F.obj Y))]
    simp only [comp_μ, whiskerRight_app, J.map_comp, Category.assoc, μ_natural_assoc]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨isoWhiskerRight i J,fun X Y => (q i.hom X Y).mp (hi X Y)⟩
  · rintro ⟨i,hi⟩
    let ff := (FullyFaithful.ofFullyFaithful J).whiskeringRight A
    let e : F ≅ H := ff.preimageIso i
    have he : whiskerRight e.hom J = i.hom := ff.map_preimage _
    refine ⟨e,fun X Y => (q e.hom X Y).mpr ?_⟩
    rw [he]
    exact hi X Y

end

namespace PicardModule

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (max z u)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    (nd : IsMugerNondegenerate C)
local notation "B" => Equivalence.functor (boundaryEquivalence k C nd)

/-- Negative induction by an invertible object goes to its monodromy
automorphism on the boundary. -/
theorem boundary_map_induction (M : PicardModule k C) (j : (Skeleton C)ˣ) :
    (B).map (M.autEquiv.symm j).asIso.hom =
      (BraidedAut.ofIdentityAut ((B).obj M) (TensorIdentityAut.monodromyEquiv k nd j)).asIso.hom := by
  have h : (B).mapAut M (M.autEquiv.symm j) = (BraidedAut.index nd ((B).obj M)).symm j := by
    rw [MulEquiv.eq_symm_apply, boundaryEquivalence_aut, MulEquiv.apply_symm_apply]
  exact congrArg (fun a => a.asIso.hom) h

variable (L : Lift ρ) {F D : Discrete G ⥤ PicardModule k C}
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) D]
    (h : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls = ρ g)
    (d : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (D.obj (Discrete.mk g)).cls = ρ g)

/-- The second cohomology translates Picard-valued lifts by twisting each
tensorator by negative induction of the corresponding invertible object. -/
theorem vadd_liftClass_iff
    (x : groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2) :
    letI := monoidal k C nd
    letI := Lift.invertibleTorsor.{z,u} nd L
    x +ᵥ liftClass nd h = liftClass nd d ↔
      ∃ (j : G → G → (Skeleton C)ˣ) (hj : IsTwistedTwoCocycle (invertibleCoefficients ρ) j),
        hj.cohomologyClass = x ∧ ∃ i : F ≅ D, ∀ a b : G,
          (μ F (Discrete.mk a) (Discrete.mk b) ≫
            ((F.obj (Discrete.mk (a*b))).autEquiv.symm (j a b)).asIso.hom) ≫
            i.hom.app (Discrete.mk (a*b)) =
            (i.hom.app (Discrete.mk a) ⊗ₘ i.hom.app (Discrete.mk b)) ≫
              μ D (Discrete.mk a) (Discrete.mk b) := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  unfold liftClass
  rw [BraidedAut.vadd_liftClass_iff.{z,u} nd L (boundary_lift_cls nd h) (boundary_lift_cls nd d)]
  refine exists_congr fun j => exists_congr fun _ => and_congr_right fun _ => ?_
  let t (X Y : Discrete G) := ((F.obj (X ⊗ Y)).autEquiv.symm (j X.as Y.as)).asIso.hom
  have q := exists_twisted_square_iff_whiskerRight (F := F) (H := D) B t
  have tm (X Y : Discrete G) : (B).map (t X Y) =
      (BraidedAut.ofIdentityAut ((B).obj (F.obj (X ⊗ Y)))
        (TensorIdentityAut.monodromyEquiv k nd (j X.as Y.as))).asIso.hom :=
    boundary_map_induction.{u,z} nd _ _
  simp only [tm] at q
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨v,hv⟩ := q.mpr ⟨i,fun X Y => hi X.as Y.as⟩
    exact ⟨v,fun a b => hv (Discrete.mk a) (Discrete.mk b)⟩
  · rintro ⟨v,hv⟩
    obtain ⟨i,hi⟩ := q.mp ⟨v,fun X Y => hv X.as Y.as⟩
    exact ⟨i,fun a b => hi (Discrete.mk a) (Discrete.mk b)⟩

end PicardModule

end CatLib
