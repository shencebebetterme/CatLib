/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:28:15 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Fiber
public import CatLib.FusionCategory.Witt.FreeLocalEmbedding
public import CatLib.FusionCategory.Witt.Condensation

/-! # Free induction respects the two realizations of a common label -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]
open Witt
namespace Base
variable {S : Base k B} {X Y : S.Extension} {Z : Witt.Model k}
  (p : Witt.Product X.model Y.model Z)
  {T W : LagrangianExtension k B}

abbrev first : LinearBraidedEmbedding k S.P.carrier Z.C := X.i.trans p.leftEmbedding

abbrev images (i : LinearBraidedEmbedding k S.P.carrier Z.C) (χ : B →* kˣ) :=
  Units.map (Skeleton.monoidHom i.F) (S.label χ)

omit [CharZero k] [Finite B] in
theorem first_pair (χ : B →* kˣ) :
    p.pairMap (X.chars χ,1) = images (S := S) (first p) χ := by
  refine (pair_left p _).trans ?_
  exact Units.ext (toSkeleton_eq_toSkeleton_iff.mpr
    ⟨p.F.mapIso (fromSkeletonToSkeletonIso (X.i.F.obj (rep (S.label χ))))⟩)

variable (i : LinearBraidedEmbedding k S.P.carrier Z.C)
    (j : LinearBraidedEmbedding k D.carrier Z.C)
    (v : (B →* kˣ) → D.U)
    (eq : ∀ χ, Units.map (Skeleton.monoidHom j.F) (v χ) =
      Units.map (Skeleton.monoidHom i.F) (S.label χ))
    (A : Z.C) [MonObj A] [IsCommMonObj A]
    (c : ∀ U, Centralizes (j.F.obj U) A)

include eq c in
omit [CharZero k] [Finite B] in
theorem free_marks (pt : IsPointedTensorCategory (C := Z.C))
    (ha : IsConnectedEtaleAlgebraObject k A) :
    letI := LocalModules.braidedFusion k A ha
    letI := (LocalModules.braidedFusion k A ha).rigid
    ∃ d : ∀ V, Centralizes (i.F.obj V) A,
      ∀ χ, Units.map (Skeleton.monoidHom (LocalModules.freeOn j.F A c)) (v χ) =
        Units.map (Skeleton.monoidHom (LocalModules.freeOn i.F A d)) (S.label χ) := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  have e (χ : B →* kˣ) : Nonempty (j.F.obj (rep (v χ)) ≅ i.F.obj (rep (S.label χ))) :=
    toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val (eq χ))
  have d (V : S.P.carrier) : Centralizes (i.F.obj V) A := by
    apply Centralizes.symm
    apply centralizes_image (D := S.P) (C := pointed Z pt) i A _ V
    intro x
    obtain ⟨χ,rfl⟩ := S.label.surjective x
    let b : rep (mark (C := S.P) (D := pointed Z pt) i (S.label χ)) ≅ j.F.obj (rep (v χ)) :=
      fromSkeletonToSkeletonIso _ ≪≫ (e χ).some.symm
    exact (c _).symm.of_mono_right b.hom
  refine ⟨d,fun χ => Units.ext (toSkeleton_eq_toSkeleton_iff.mpr ⟨?_⟩)⟩
  exact (IsLocalModule A).isoMk ((rightModuleMonad A).free.mapIso (e χ).some)

end Base
end CatLib.PointedBraidedFusion