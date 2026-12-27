/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:44:55 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardMonodromy
public import CatLib.TensorCategory.Center.NondegeneratePicard
public import CatLib.TensorCategory.Extension.InvertibleCoefficients

/-! # Automorphisms of a relative product in the Picard groupoid

The second coefficient passes through the first module by the action of
the Picard boundary. Negative induction identifies the product of module
equivalences with this multiplication on invertible objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory FusionCenter BraidedAutEquivClass PicardClasses
open TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (max z u)} [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] (M N : PicardModule k C)
local notation "R" => reverseBraided (A := C)
local notation "T" => M.centralTransport
local notation "A" => invertibleAction k C (positiveBoundary k C M.cls)
local notation "U" => monodromyHom C

/-- Acting by the boundary is transport in the direction opposite to
the central functor of the first bimodule. -/
theorem transport_negative :
    ∃ S : LinearBraidedEquivalence k C C,
      Nonempty ((R) ⋙ (T) ≅ S.equiv.functor ⋙ (R)) ∧
      ∀ u : (Skeleton C)ˣ,
        transportEquiv S.equiv (((U) ((A) u))⁻¹) = ((U) u)⁻¹ := by
  obtain ⟨S,i⟩ := exists_negative M.morita.transport M.positive
  let b := (M.positiveSymmetry)⁻¹
  have eq : b.val = of M.morita.transport := inv_inv _
  have r : (positiveBoundary k C M.cls)⁻¹ = of S := by
    change (restrictionHom k C M.positiveSymmetry)⁻¹ = _
    rw [← map_inv]
    exact (restriction_eq_iff b (of S)).mpr
      ⟨M.morita.transport,S,eq.symm,rfl,i⟩
  refine ⟨S,⟨i.choose⟩,fun u => ?_⟩
  rw [map_inv, monodromyHom_natural]
  change ((U) (invertibleAction k C (of S) ((A) u)))⁻¹ = _
  rw [← r, map_inv]
  exact congrArg (fun t => ((U) t)⁻¹) ((A).symm_apply_apply u)

variable [CharZero k]
local notation "P" => M.product N

/-- Evaluate the second automorphism after moving the test object
through the first bimodule. -/
theorem centralChange_after (d : ModuleEquivalence C N.carrier N.carrier) (Y : C) :
    (centralChange.{u,z} N (N.bimoduleEquivalence N d)).hom.app ((T).obj ((R).obj Y)) =
      N.centralTransport.map ((T).map ((R).map ((((U) ((A)
        (N.autEquiv (Aut.of (asIso (ofEquivalence d))))))⁻¹).app Y))) := by
  obtain ⟨S,⟨i⟩,h⟩ := transport_negative.{u,z} M
  let u := N.autEquiv (Aut.of (asIso (ofEquivalence d)))
  let s := ((U) ((A) u))⁻¹
  let F := S.equiv.functor
  have t : (((U) u)⁻¹).app (F.obj Y) = F.map (s.app Y) := by
    rw [← h u]
    exact transport_app S.equiv s Y
  let α := (centralChange.{u,z} N (N.bimoduleEquivalence N d)).hom
  let f := i.hom.app Y
  apply (cancel_mono (N.centralTransport.map f)).mp
  have a : α.app ((T).obj ((R).obj Y)) ≫ N.centralTransport.map f =
      N.centralTransport.map f ≫ α.app ((R).obj (F.obj Y)) :=
    (α.naturality f).symm
  rw [a, centralChange_negative.{u,z} N d (F.obj Y), t, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg N.centralTransport.map (i.hom.naturality (s.app Y)).symm

variable (nd : IsMugerNondegenerate C)
    (e : ModuleEquivalence C M.carrier M.carrier)
    (d : ModuleEquivalence C N.carrier N.carrier)
    (g : ModuleEquivalence C (M.product N).carrier (M.product N).carrier)
local notation "E" => M.bimoduleEquivalence M e
local notation "D" => N.bimoduleEquivalence N d

/-- The monodromy formula holds before assuming nondegeneracy. -/
theorem monodromy_product
    (h : M.IsProductChange N (E) (D) ((P).bimoduleEquivalence (P) g)) :
    (U) ((P).autEquiv (Aut.of (asIso (ofEquivalence g)))) =
      (U) (M.autEquiv (Aut.of (asIso (ofEquivalence e)))) *
      (U) ((A) (N.autEquiv (Aut.of (asIso (ofEquivalence d))))) := by
  apply inv_injective
  rw [mul_inv_rev, mul_comm]
  apply TensorIdentityAut.ext
  intro Y
  let v := (productComparison.{u,z} M N).hom
  let Z := (R).obj Y
  have w := NatTrans.congr_app ((isProductChange_iff.{u,z} M N (E) (D) ((P).bimoduleEquivalence (P) g)).mp h) Z
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Z] at w
  rw [centralChange_negative.{u,z} M e Y, centralChange_negative.{u,z} (P) g Y] at w
  rw [centralChange_after.{u,z} M N d Y] at w
  rw [TensorIdentityAut.mul_app]
  let ff : (R).FullyFaithful := by
    let := reverseBraiding C
    exact centerOfBraidedFullyFaithful
  let := ff.faithful
  apply (R).map_injective
  apply (P).centralTransport.map_injective
  apply (cancel_epi (v.app Z)).mp
  rw [w, ← v.naturality, Functor.comp_map, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Category.assoc]

/-- In the nondegenerate case the actual relative product acts on invertible
classes by the action of the first Picard boundary on the second class. -/
theorem autEquiv_product
    (h : M.IsProductChange N (E) (D) ((P).bimoduleEquivalence (P) g)) :
    (P).autEquiv (Aut.of (asIso (ofEquivalence g))) =
      M.autEquiv (Aut.of (asIso (ofEquivalence e))) *
      invertibleAction k C (nondegenerateBoundaryIso k C nd M.cls)
        (N.autEquiv (Aut.of (asIso (ofEquivalence d)))) := by
  let := BraidedFusionCategory.ofExisting k C
  apply monodromyHom_injective k nd
  rw [map_mul]
  exact monodromy_product.{u,z} M N e d g h

/-- The coefficient identity characterizes those module automorphisms
that actually lift the input pair to the relative product. -/
theorem isProductChange_iff_autEquiv :
    M.IsProductChange N (E) (D) ((P).bimoduleEquivalence (P) g) ↔
      (P).autEquiv (Aut.of (asIso (ofEquivalence g))) =
        M.autEquiv (Aut.of (asIso (ofEquivalence e))) *
        invertibleAction k C (nondegenerateBoundaryIso k C nd M.cls)
          (N.autEquiv (Aut.of (asIso (ofEquivalence d)))) := by
  refine ⟨autEquiv_product.{u,z} M N nd e d g,fun h => ?_⟩
  obtain ⟨b,hb,_⟩ := exists_productLift.{u,z} M N e d
  have q := h.trans (autEquiv_product.{u,z} M N nd e d b hb).symm
  have t : ofEquivalence g = ofEquivalence b :=
    congrArg (fun x => x.asIso.hom) ((P).autEquiv.injective q)
  obtain ⟨i⟩ := (ofEquivalence_eq_iff g b).mp t
  exact hb.of_iso (Iso.refl _) (Iso.refl _) (((P).positiveLift (P)).mapIso i.symm)

end CatLib.PicardModule
