/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:40:06 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedPushout
public import CatLib.FusionCategory.TransparentDescent
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.CondensationTransport

/-! # Recognizing a relative algebra after transparent descent

An augmented equivalence out of the local module category sends the relative
algebra of `A → B` to the pushout of `F(B)` along the character of `F(A)`.
A compatible epimorphism onto a nonzero algebra recognizes this pushout,
as does the expected Frobenius–Perron dimension for a connected étale target.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (tr : ∀ X : C, Centralizes X A) (ha : IsConnectedEtaleAlgebraObject k A)
    (dom : IsDominant F) (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k A = fusionGlobalFPDim (C := D) k)
    (u : A ⟶ B) [IsMonHom u] {Z : Mon D} (f : F.mapMon.obj (Mon.mk B) ⟶ Z)
    (h : F.map u ≫ f.hom = χ.hom ≫ MonObj.one (X := Z.X))

local notation "E" => augmentedEquivalence F tr ha dom χ dim
local notation "L" => fromExtension u

/-- The map out of the relative algebra supplied by the pushout. -/
def relativeAlgebraMap :
    (E).equiv.functor.mapMon.obj (L).toMon ⟶ Z := by
  letI := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  exact RightModules.descentMap F u χ tr (dom.transparent_image F tr) ha.1.2 f h

/-- The dimension of the image is the relative dimension, independently of
the realization of the local category. -/
theorem relativeFPDim :
    fusionFPDim k B =
      fusionFPDim k A * fusionFPDim k ((E).equiv.functor.obj (L).X) := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let T := (E).equiv.functor
  have m := fusionFPDim_map k T (fun X Y => (Functor.Monoidal.μIso T X Y).symm)
    (Functor.Monoidal.εIso T).symm (L).X
  exact (fpDim_carrier k A ha (L).X).trans (congrArg (fusionFPDim k A * ·) m.symm)

variable (hb : IsConnectedEtaleAlgebraObject k B)
include hb

theorem relativeAlgebra_isIso_iff_epi (nz : ¬ IsZero Z.X) :
    IsIso (relativeAlgebraMap F tr ha dom χ dim u f h) ↔ Epi f.hom := by
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) F).2
  let q := RightModules.descentProjection F u χ tr (dom.transparent_image F tr) ha.1.2
  let p := relativeAlgebraMap F tr ha dom χ dim u f h
  have e : q.hom ≫ p.hom = f.hom := congrArg Mon.Hom.hom
    (RightModules.descentProjection_map F u χ tr (dom.transparent_image F tr) ha.1.2 f h)
  constructor
  · intro hp
    have : IsIso p.hom := (Mon.forget D).map_isIso p
    rw [← e]
    infer_instance
  · intro hf
    let := braidedFusion k A ha
    let := (braidedFusion k A ha).rigid
    have c := (fromExtension_connectedEtale k A u hb).map
      (E).equiv.functor (E).equiv.fullyFaithfulFunctor
    have := c.splitMono p.hom nz
    have := epi_of_epi_fac e
    have : IsIso ((Mon.forget D).map p) := isIso_of_mono_of_epi p.hom
    exact isIso_of_reflects_iso p (Mon.forget D)

theorem relativeAlgebra_isIso_of_fpDim (hz : IsConnectedEtaleAlgebraObject k Z.X)
    (size : fusionFPDim k B = fusionFPDim k A * fusionFPDim k Z.X) :
    IsIso (relativeAlgebraMap F tr ha dom χ dim u f h) := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  have c := (fromExtension_connectedEtale k A u hb).map
    (E).equiv.functor (E).equiv.fullyFaithfulFunctor
  let p := relativeAlgebraMap F tr ha dom χ dim u f h
  have eq := (relativeFPDim F tr ha dom χ dim u).symm.trans size
  have a := (fusionFPDim_pos_of_nonzero k A ha.not_isZero).ne'
  have : IsIso ((Mon.forget D).map p) :=
    c.isIso_of_fpDim hz p.hom (mul_left_cancel₀ a eq)
  exact isIso_of_reflects_iso p (Mon.forget D)

end CatLib.LocalModules
