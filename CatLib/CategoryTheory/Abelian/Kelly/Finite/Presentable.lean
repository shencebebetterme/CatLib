/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:00:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Diagram


/-! # Two-term presentations characterize the finite closure
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]

instance : (fp k X).ContainsZero where
  exists_zero := ⟨_,isZero_zero _,(fp k X).prop_of_isInitial _ (isZero_zero _).isInitial⟩

instance : (fp k X).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_,_,h,hf⟩
    exact (fp k X).prop_of_isColimit h (fun j => by cases j; exact hf.1; exact hf.2)

instance : (fp k X).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J hJ := by
    classical
    let := Fintype.ofFinite J
    constructor
    rintro M ⟨p⟩
    let t : J → Ambient k X := fun j => p.diag.obj ⟨j⟩
    have hf : fp k X (⨁ t) :=
      (fp k X).prop_of_isColimit (biproduct.isColimit t) (fun j => p.prop_diag_obj j)
    let e : p.diag ≅ Discrete.functor t := Discrete.natIsoFunctor
    exact (fp k X).prop_of_iso
      ((IsLimit.postcomposeHomEquiv e _).symm p.isLimit |>.conePointUniqueUpToIso
        (biproduct.isLimit t)).symm hf

variable {M : Ambient k X}

/-- The finite closure contains all iterated finite sums. -/
theorem Sums.fp (h : Sums (represent k X).obj M) : Finite.fp k X M := by
  classical
  induction h with
  | single A => exact ((gen k (empty X)).obj A).property
  | two _ _ a b =>
    exact (Finite.fp k X).prop_of_isColimit_binaryCofan
      (BinaryBiproduct.isColimit _ _) a b
  | @sum J _ f _ ih =>
    let := Fintype.ofFinite J
    exact (Finite.fp k X).prop_of_isColimit (biproduct.isColimit f) (fun j => ih j.as)

theorem Presentation.fp (p : Presentation (represent k X).obj M) : Finite.fp k X M :=
  (Finite.fp k X).prop_of_isColimit_cokernelCofork (p.coker.isColimit p.zero) p.left.fp p.right.fp

/-- Lemma 5, expressed as a cokernel of a single arrow. -/
theorem fp_iff (M : Ambient k X) :
    fp k X M ↔ Nonempty (Presentation (represent k X).obj M) := by
  refine ⟨fun h => ?_,fun ⟨p⟩ => p.fp⟩
  refine generated_induction k (empty X)
    (fun N => Nonempty (Presentation (represent k X).obj N.obj))
    (fun A => ⟨Presentation.of_sum (.single A)⟩) ?_ ?_ ⟨M,h⟩
  · rintro A B e ⟨p⟩
    exact ⟨p.of_iso ((fp k X).ι.mapIso e)⟩
  · intro J _ _ F c hc ih
    exact ⟨Diagram.presentation (D := F ⋙ (fp k X).ι) (fun j => (ih j).some)
      (isColimitOfPreserves _ hc)⟩

end CatLib.Kelly.Finite
