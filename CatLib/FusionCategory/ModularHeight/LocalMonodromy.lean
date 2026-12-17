/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:51:58 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Branch
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # Restricting monodromy characters to local modules

Inserting a free generator conjugates the ambient double braiding to
the local one. This identifies the character on every branching column.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits TensorIdentityAut RightModules
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (R : C) [MonObj R] [IsCommMonObj R]
    {X : C} (cent : Centralizes X R)
local notation "L" => LocalModules R
local notation "F" => Monad.free (rightModuleMonad R)

/-- The free local module on a centralizing object. -/
def freeLocal : L :=
  ⟨(F).obj X, (isLocalModule_free_iff R X).mpr cent⟩

theorem freeLocal_invertible (hx : IsTensorInvertible X) :
    IsTensorInvertible (freeLocal R cent) := by
  let Y := (Xᘁ : C)
  let N := freeLocal R (show Centralizes Y R from cent.dual_left)
  let := (hx.pairing_isIso Y).1
  let e := Functor.Monoidal.μIso (F) Y X ≪≫ (F).mapIso (asIso (ε_ X Y)) ≪≫
    (Functor.Monoidal.εIso (F)).symm
  let u : N ⊗ freeLocal R cent ≅ 𝟙_ L := ObjectProperty.isoMk (IsLocalModule R) e
  exact ⟨N,⟨β_ _ _ ≪≫ u⟩,⟨u⟩⟩

/-- Free induction intertwines ambient and local double braidings. -/
theorem freeLocal_monodromy (N : L) :
    (freeTensorIso R X N.obj).hom.f ≫
      (LocalModules.forget R).map (doubleBraiding (freeLocal R cent) N).hom =
    (doubleBraiding X N.obj.A).hom ≫ (freeTensorIso R X N.obj).hom.f := by
  rw [freeTensorIso_hom, Category.assoc]
  change _ ≫ tensorQuotient (freeLocal R cent).obj N.obj ≫ _ = _
  simp only [doubleBraiding, Iso.trans_hom, Functor.map_comp, Category.assoc]
  erw [LocalModules.quotient_braiding_assoc, LocalModules.quotient_braiding,
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc]
  rfl

theorem freeLocal_scalar (N : L) (a : ℂ) :
    (doubleBraiding (freeLocal R cent) N).hom = a • 𝟙 _ ↔
      (doubleBraiding X N.obj.A).hom = a • 𝟙 _ := by
  let U := LocalModules.forget R
  let f : X ⊗ N.obj.A ≅ (U.obj (freeLocal R cent ⊗ N)) :=
    (rightModuleMonad R).forget.mapIso (freeTensorIso R X N.obj)
  have eq : f.hom ≫ U.map (doubleBraiding (freeLocal R cent) N).hom =
      (doubleBraiding X N.obj.A).hom ≫ f.hom := freeLocal_monodromy R cent N
  rw [← U.map_injective.eq_iff, U.map_smul, U.map_id, ← cancel_epi f.hom, eq,
    Linear.comp_smul, Category.comp_id]
  conv => rhs; rw [← cancel_mono f.hom, Linear.smul_comp, Category.id_comp]

end

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (g : (Skeleton C)ˣ)

theorem character_scalar (Y : C) (a : ℂ) :
    (monodromyHom C g).app Y = a • 𝟙 Y ↔
      (doubleBraiding ((fromSkeleton C).obj g.val) Y).hom = a • 𝟙 _ := by
  let X := (fromSkeleton C).obj g.val
  let := (invertibleRepresentative g).isEquivalence_tensorLeft
  rw [← (tensorLeft X).map_injective.eq_iff]
  change X ◁ (ofInvertible (invertibleRepresentative g)).app Y = X ◁ (a • 𝟙 Y) ↔ _
  rw [ofInvertible_spec, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]

end
section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (R : C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
local notation "L" => LocalModules R
local notation "F" => Monad.free (rightModuleMonad R)

/-- The vacuum column detects centralization of the algebra. -/
theorem centralizes_of_columns :
    letI := LocalModules.braidedFusion ℂ R hR
    letI := (LocalModules.braidedFusion ℂ R hR).rigid
    ∀ (w : (Skeleton L)ˣ) (g : (Skeleton C)ˣ),
      (∀ j : SimpleClass L, (monodromyHom C g).app j.rep.obj.A =
        ((monodromyHom L w).simpleScalar ℂ j : ℂ) • 𝟙 j.rep.obj.A) →
      Centralizes ((fromSkeleton C).obj g.val) R := by
  let := hR.1.1
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  intro w g h
  let U := LocalModules.forget R
  let s := monodromyHom C g
  let t := monodromyHom L w
  have eq (N : L) : s.app (U.obj N) = U.map (t.app N) := by
    apply Semisimple.map_ext_simple U (IsMultifusionCategory.semisimple (k := ℂ) N)
    intro j f
    have e : s.app (U.obj j.rep) = U.map (t.app j.rep) := by
      rw [t.simpleScalar_spec ℂ, U.map_smul, U.map_id]
      exact h j
    rw [s.naturality, e, ← U.map_comp, ← U.map_comp, t.naturality]
  have u : t.app (𝟙_ L) = 𝟙 _ := by
    rw [← one_smul ℂ (𝟙 _), character_scalar, one_smul]
    exact (Centralizes.unit_left _).symm
  have v := eq (𝟙_ L)
  rw [u, U.map_id] at v
  change (doubleBraiding _ R).hom = 𝟙 _
  rw [← ofInvertible_spec (invertibleRepresentative g)]
  change (fromSkeleton C).obj g.val ◁ s.app (U.obj (𝟙_ L)) = _
  rw [v, whiskerLeft_id]
  rfl

variable (nd : IsMugerNondegenerate C)

include nd in
/-- Membership in the branch of an invertible local module can be tested
on all columns by comparing ambient and local monodromy. -/
theorem occurs_iff_columns :
    letI := LocalModules.braidedFusion ℂ R hR
    letI := (LocalModules.braidedFusion ℂ R hR).rigid
    ∀ (w : (Skeleton L)ˣ) (g : (Skeleton C)ˣ),
      Occurs g ((fromSkeleton L).obj w.val).obj.A ↔
      ∀ j : SimpleClass L, (monodromyHom C g).app j.rep.obj.A =
        ((monodromyHom L w).simpleScalar ℂ j : ℂ) • 𝟙 j.rep.obj.A := by
  let := hR.1.1
  let := RightModules.rigid ℂ R hR.1.2
  let := RightModules.fusion ℂ R hR
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  intro w g
  let X := (fromSkeleton C).obj g.val
  let W := (fromSkeleton L).obj w.val
  let t := monodromyHom L w
  have test (cent : Centralizes X R) :
      (∀ j : SimpleClass L, (monodromyHom C g).app j.rep.obj.A =
        (t.simpleScalar ℂ j : ℂ) • 𝟙 j.rep.obj.A) ↔ Nonempty (freeLocal R cent ≅ W) := by
    let N := freeLocal R cent
    have hn : IsTensorInvertible N := freeLocal_invertible R cent (invertibleRepresentative g)
    let s := ofInvertible hn
    have scalar (j : SimpleClass L) :
        (monodromyHom C g).app j.rep.obj.A = (t.simpleScalar ℂ j : ℂ) • 𝟙 j.rep.obj.A ↔
          s.app j.rep = t.app j.rep := by
      rw [character_scalar, ← freeLocal_scalar R cent, ← ofInvertible_spec hn,
        t.simpleScalar_spec ℂ]
      have hh : (t.simpleScalar ℂ j : ℂ) • 𝟙 (N ⊗ j.rep) = N ◁ ((t.simpleScalar ℂ j : ℂ) • 𝟙 j.rep) := by
        rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
      rw [hh]
      let := hn.isEquivalence_tensorLeft
      exact (tensorLeft N).map_injective.eq_iff
    simp_rw [scalar]
    constructor
    · intro equal
      have e : s = t := by
        apply TensorIdentityAut.ext
        intro Y
        apply hom_ext_from_simple ℂ
        intro j f
        rw [s.naturality, t.naturality, equal]
      have same : ((isTensorInvertible_iff_isUnit N).mp hn).unit = w := by
        apply monodromyHom_injective ℂ (LocalModules.nondegenerate ℂ R hR nd)
        rw [monodromyHom_apply]
        exact e
      apply toSkeleton_eq_toSkeleton_iff.mp
      change toSkeleton N = toSkeleton ((fromSkeleton L).obj w.val)
      rw [toSkeleton_fromSkeleton_obj]
      exact congrArg Units.val same
    · rintro ⟨i⟩ j
      exact congrArg (fun v : TensorIdentityAut L => v.app j.rep)
        (ofInvertible_congr hn (invertibleRepresentative w) i)
  rw [occurs_iff_class R hR]
  change toSkeleton ((F).obj X) = toSkeleton W.obj ↔ _
  rw [toSkeleton_eq_toSkeleton_iff]
  constructor
  · rintro ⟨i⟩
    have mono : Mono i.hom.f := (rightModuleMonad R).forget.map_mono i.hom
    have cent := (isLocalModule_free_iff R X).mp (isLocalModule_of_mono i.hom W.property)
    exact (test cent).mpr ⟨ObjectProperty.isoMk (IsLocalModule R) i⟩
  · intro h
    obtain ⟨e⟩ := (test (centralizes_of_columns R hR w g h)).mp h
    exact ⟨(IsLocalModule R).ι.mapIso e⟩

end
end CatLib.ModularHeight
