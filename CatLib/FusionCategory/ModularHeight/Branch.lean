/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:49:55 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.CategoryTheory.Monoidal.InvertibleMap

/-! # Invertible constituents of a branch

Freeness identifies constituents of the underlying object of an
invertible local module with its preimages under induction.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The simple represented by an invertible class occurs in an object. -/
def Occurs {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C]
    (g : (Skeleton C)ˣ) (Y : C) : Prop :=
  ∃ f : (fromSkeleton C).obj g.val ⟶ Y, f ≠ 0

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

theorem skeleton_map (g : (Skeleton C)ˣ) :
    Skeleton.monoidHom F g.val = toSkeleton (F.obj ((fromSkeleton C).obj g.val)) := rfl

/-- The map on invertible classes sends objects to their functorial images. -/
theorem image_unit {X : C} (hx : IsTensorInvertible X) :
    (Units.map (Skeleton.monoidHom F)) ((isTensorInvertible_iff_isUnit X).mp hx).unit =
      ((isTensorInvertible_iff_isUnit _).mp (hx.map F)).unit := by
  apply Units.ext
  change toSkeleton (F.obj ((fromSkeleton C).obj (toSkeleton X))) = toSkeleton (F.obj X)
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso ((skeletonEquivalence C).counitIso.app X)⟩

end

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (R : C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
local notation "L" => LocalModules R
local notation "F" => Monad.free (rightModuleMonad R)

include hR in
theorem occurs_iff_free_iso (g : (Skeleton C)ˣ) (Y : RightModules R) [Simple Y] :
    Occurs g Y.A ↔ Nonempty ((F).obj ((fromSkeleton C).obj g.val) ≅ Y) := by
  let := hR.1.1
  let := RightModules.rigid ℂ R hR.1.2
  let := RightModules.fusion ℂ R hR
  let := FusionCategory.simpleUnit (C := RightModules R) ℂ
  let X := (fromSkeleton C).obj g.val
  let : Simple ((F).obj X) := ((invertibleRepresentative g).map (F)).simple
  let e := (rightModuleMonad R).adj.homEquiv X Y
  constructor
  · rintro ⟨f,hf⟩
    let : Nontrivial ((F).obj X ⟶ Y) := e.nontrivial_congr.mpr ⟨f,0,hf⟩
    obtain ⟨u,hu⟩ := exists_ne (0 : (F).obj X ⟶ Y)
    let := isIso_of_hom_simple hu
    exact ⟨asIso u⟩
  · rintro ⟨u⟩
    let : Nontrivial ((F).obj X ⟶ Y) := ⟨u.hom,0,(isIso_iff_nonzero u.hom).mp u.isIso_hom⟩
    let : Nontrivial (X ⟶ Y.A) := e.nontrivial_congr.mp inferInstance
    exact exists_ne (0 : X ⟶ Y.A)

/-- The free and local modules agree as classes in the full module category. -/
theorem occurs_iff_class :
    letI := hR.1.1
    letI := RightModules.rigid ℂ R hR.1.2
    letI := RightModules.fusion ℂ R hR
    letI := LocalModules.braidedFusion ℂ R hR
    ∀ (w : (Skeleton L)ˣ) (g : (Skeleton C)ˣ),
      Occurs g ((fromSkeleton L).obj w.val).obj.A ↔
        Skeleton.monoidHom (F) g.val = Skeleton.monoidHom (IsLocalModule R).ι w.val := by
  let := hR.1.1
  let := RightModules.rigid ℂ R hR.1.2
  let := RightModules.fusion ℂ R hR
  let := LocalModules.braidedFusion ℂ R hR
  let := FusionCategory.simpleUnit (C := RightModules R) ℂ
  intro w g
  let : Simple ((fromSkeleton L).obj w.val).obj :=
    ((invertibleRepresentative w).map (IsLocalModule R).ι).simple
  exact (occurs_iff_free_iso R hR g _).trans toSkeleton_eq_toSkeleton_iff.symm

/-- For a local involution all powers of the square of a lift lie in the vacuum. -/
theorem occurs_square_pow :
    letI := LocalModules.braidedFusion ℂ R hR
    ∀ (w : (Skeleton L)ˣ), w ^ 2 = 1 → ∀ g : (Skeleton C)ˣ,
      Occurs g ((fromSkeleton L).obj w.val).obj.A → ∀ k : ℕ, Occurs ((g ^ 2) ^ k) R := by
  let := hR.1.1
  let := RightModules.rigid ℂ R hR.1.2
  let := RightModules.fusion ℂ R hR
  let := LocalModules.braidedFusion ℂ R hR
  let := FusionCategory.simpleUnit (C := RightModules R) ℂ
  intro w sq g hg k
  have h := (occurs_iff_class R hR w g).mp hg
  apply (occurs_iff_free_iso R hR _ (𝟙_ (RightModules R))).mpr
  apply toSkeleton_eq_toSkeleton_iff.mp
  change Skeleton.monoidHom (F) ((g.val ^ 2) ^ k) = 1
  have sw : w.val ^ 2 = 1 := congrArg Units.val sq
  rw [map_pow, map_pow, h, ← map_pow _ w.val, sw, map_one, one_pow]

end
end CatLib.ModularHeight
