/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:57:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DegreeOnePairing
public import CatLib.FusionCategory.Frobenius.FiberProduct
public import CatLib.FusionCategory.Frobenius.MultiplicityPairing

/-! # Local freeness at a connected étale fiber

For a representing algebra with compatible unit and product, the residue
pairing between opposite column modules agrees with the categorical
pairing for the fiber. Its perfection lifts the degree-one isomorphisms
on simple multiplicities from the fiber to the localized modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]
    {A : C} [MonObj A]
    (e : ∀ U : C, (U ⟶ A) ≃ₗ[ℂ] ColumnFiber X U m)
    (enat : ∀ {U V : C} (f : U ⟶ V) (x : V ⟶ A), e U (f ≫ x) = fiberMap X m f (e V x))
    (eunit : e (𝟙_ C) η[A] = toColumnFiber X (𝟙_ C) m 1)
    (emul : ∀ {U V : C} (x : U ⟶ A) (y : V ⟶ A),
      e (U ⊗ V) ((x ⊗ₘ y) ≫ μ[A]) = fiberProduct X m U V (e U x) (e V y))
    (he : IsConnectedEtaleAlgebraObject ℂ A)

local notation "R" => InvariantAlgebra X

theorem pairingAt_eq_fiberProduct {U V : C} (c : 𝟙_ C ⟶ U ⊗ V)
    (f : ColumnFiber X U m) (g : ColumnFiber X V m) :
    residueEquiv X m (pairingAt X m c f g) =
      unitFiberEquiv X m (fiberMap X m c (fiberProduct X m U V f g)) := by
  obtain ⟨a,rfl⟩ := toColumnFiber_surjective X U m f
  obtain ⟨b,rfl⟩ := toColumnFiber_surjective X V m g
  rw [pairingAt_apply, fiberProduct_mk, fiberMap_mk]
  exact (unitFiberEquiv_tmul X m _).symm

include eunit in
theorem unitFiberEquiv_smul (t : A ⟶ 𝟙_ C) (ht : η[A] ≫ t = 𝟙 _) (z : 𝟙_ C ⟶ A) :
    unitFiberEquiv X m (e (𝟙_ C) z) • 𝟙 (𝟙_ C) = z ≫ t := by
  have h : unitFiberEquiv X m (e (𝟙_ C) η[A]) = 1 := by
    rw [eunit]
    exact (unitFiberEquiv_tmul X m 1).trans (map_one _)
  have hz : unitFiberEquiv X m (e (𝟙_ C) z) • η[A] = z := by
    apply (e (𝟙_ C)).injective
    apply (unitFiberEquiv X m).injective
    rw [map_smul, map_smul, h, smul_eq_mul, _root_.mul_one]
  rw [← ht, ← Linear.smul_comp, hz]

include enat eunit emul in
theorem pairingAt_smul_id {U V : C} (t : A ⟶ 𝟙_ C) (ht : η[A] ≫ t = 𝟙 _)
    (c : 𝟙_ C ⟶ U ⊗ V) (f : U ⟶ A) (g : V ⟶ A) :
    residueEquiv X m (pairingAt X m c (e U f) (e V g)) • 𝟙 (𝟙_ C) =
      c ≫ (f ⊗ₘ g) ≫ μ[A] ≫ t := by
  rw [pairingAt_eq_fiberProduct, ← emul, ← enat, unitFiberEquiv_smul X m e eunit t ht,
    Category.assoc, Category.assoc]

include enat eunit emul he

/-- The coevaluation pairing between a simple block and its dual is perfect
over the actual residue field, transported from the representing object. -/
theorem pairingAt_perfect_of_etale (U : C) [Simple U] :
    (pairingAt X m (η_ U (Uᘁ))).IsPerfPair := by
  obtain ⟨t,ht⟩ := FiberPairing.exists_retraction ℂ he
  let P := MultiplicityPairing.pairing ℂ U t
  let := MultiplicityPairing.perfect ℂ U he t ht
  let := FusionCategory.simpleUnit (C := C) ℂ
  have eq (f : U ⟶ A) (g : (Uᘁ : C) ⟶ A) :
      P f g = residueEquiv X m (pairingAt X m (η_ U (Uᘁ)) (e U f) (e (Uᘁ) g)) := by
    apply smul_left_injective ℂ (id_nonzero (𝟙_ C))
    exact (MultiplicityPairing.pairing_smul_id ℂ U t f g).trans
      (pairingAt_smul_id X m e enat eunit emul t ht (η_ U (Uᘁ)) f g).symm
  let := Ideal.Quotient.field m
  let := finite_columns_complex X U
  let := Module.Finite.base_change R (R ⧸ m) (ColumnModule X U)
  apply LinearMap.IsPerfPair.of_injective
  · intro x y h
    obtain ⟨f,rfl⟩ := (e U).surjective x
    obtain ⟨g,rfl⟩ := (e U).surjective y
    apply congrArg (e U)
    apply (LinearMap.IsPerfPair.bijective_left P).injective
    apply LinearMap.ext
    intro z
    rw [eq, eq, h]
  · intro x y h
    obtain ⟨f,rfl⟩ := (e (Uᘁ)).surjective x
    obtain ⟨g,rfl⟩ := (e (Uᘁ)).surjective y
    apply congrArg (e (Uᘁ))
    apply (LinearMap.IsPerfPair.bijective_right P).injective
    apply LinearMap.ext
    intro z
    rw [LinearMap.flip_apply, LinearMap.flip_apply, eq, eq]
    exact congrArg (residueEquiv X m) (DFunLike.congr_fun h (e U z))

/-- The local conclusion of §2.2 for simple multiplicities, given that
the representing fiber is connected étale and that the degree-one
generators give both multiplicity spaces on this fiber. -/
theorem localized_bijective_of_etale (U : C) [Simple U]
    (hu : Function.Bijective (fiberGenerator X U m))
    (hv : Function.Bijective (fiberGenerator X (Uᘁ) m)) :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne X U)) :=
  localized_bijective_degreeOne X m (η_ U (Uᘁ)) hu hv
    (pairingAt_perfect_of_etale X m e enat eunit emul he U)

end CatLib.Frobenius.BraidCoinvariants
