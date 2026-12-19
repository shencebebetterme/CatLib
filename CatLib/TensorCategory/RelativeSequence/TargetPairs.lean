/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:30:40 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.DeligneTarget

/-! # Tensor products of exterior pairs in the relative target -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
open MonoidalOpposite
universe m
variable {k : Type v} [Field k] {C : Type*} {M : Type m} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M]
    [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

abbrev includeAt (X : C) := Prod.sectR X M ⋙ T.tensor.obj

open Functor.LeftLinear

/-- Evaluate a commuting endofunctor on a whole exterior slice
using only its value on the generating slice. -/
def evaluatePair (H : N ⥤ N) (lin : letI := rightAction T; H.LeftLinear Cᴹᵒᵖ)
    (X : C) (F : M ⥤ M) (e : slice T ⋙ H ≅ F ⋙ includeAt T X) (Y : C) :
    includeAt T Y ⋙ H ≅ F ⋙ includeAt T (X ⊗ Y) := by
  letI := rightAction T
  letI := lin
  let R := (act T).obj Y
  let l : H ⋙ R ≅ R ⋙ H :=
    NatIso.ofComponents (fun n => μₗIso H (mop Y) n) (fun f => μₗ_naturality_right H (mop Y) f)
  let u : includeAt T X ⋙ R ≅ includeAt T (X ⊗ Y) :=
    NatIso.ofComponents (fun m => comp T X Y m) (by
      intro m n f
      have a := comp_map T (X := Y) (𝟙 X) f
      rw [id_whiskerRight] at a
      exact a)
  exact Functor.isoWhiskerRight ((sliceIso T).app Y).symm H ≪≫
    Functor.isoWhiskerLeft (slice T) l.symm ≪≫ Functor.isoWhiskerRight e R ≪≫
    Functor.isoWhiskerLeft F u

variable {D U : Type*} [Category.{v} D] [Category.{v} U]
    [Abelian D] [Linear k D] [MonoidalCategory D]
    [Abelian U] [Linear k U] [MonoidalCategory U]
    (G : D ≌ RightExactLinearFunctor k M M) [G.functor.Monoidal]
    (S : DeligneTensorProduct.{v,v+1} k C D U)

local notation "K" => S.tensor.obj

/-- On pairs the multiplication is componentwise with the outer functor first.
The unit is the pair of the unit of C and the identity endofunctor. -/
theorem target_pairs :
    letI := rightAction T
    ∀ (d : U ≌ DualModuleCategory Cᴹᵒᵖ N k) [d.functor.Monoidal],
    (S.tensor.obj ⋙ d.functor ⋙ restriction T ≅ RexExterior.exterior T G) →
    Nonempty (𝟙_ U ≅ (K).obj (𝟙_ C,𝟙_ D)) ∧
    ∀ X Y q r, Nonempty ((K).obj (X,q) ⊗ (K).obj (Y,r) ≅ (K).obj (X ⊗ Y,q ⊗ r)) := by
  let := rightAction T
  intro d _ w
  let E := d.functor ⋙ restriction T
  let H (X : C) (q : D) := (d.functor.obj ((K).obj (X,q))).unmop.obj
  let V (q : D) := (G.functor.obj q).obj
  let e (X : C) (q : D) : slice T ⋙ (H X q).toFunctor ≅ V q ⋙ includeAt T X :=
    (rightExactLinear k M N).ι.mapIso (w.app (X,q))
  constructor
  · let a : slice T ≅ V (𝟙_ D) ⋙ includeAt T (𝟙_ C) :=
      Functor.isoWhiskerRight ((rightExactLinear k M M).ι.mapIso (Functor.Monoidal.εIso G.functor))
        (slice T)
    refine ⟨E.asEquivalence.fullyFaithfulFunctor.preimageIso
      ((restriction T).mapIso (Functor.Monoidal.εIso d.functor).symm ≪≫ ?_)⟩
    exact ObjectProperty.isoMk _ (a ≪≫ (e _ _).symm)
  · intro X Y q r
    let b : V r ⋙ V q ≅ V (q ⊗ r) :=
      (rightExactLinear k M M).ι.mapIso (Functor.Monoidal.μIso G.functor q r)
    let c := evaluatePair T (H X q).toFunctor (H X q).linear X (V q) (e X q) Y
    refine ⟨E.asEquivalence.fullyFaithfulFunctor.preimageIso
      ((restriction T).mapIso (Functor.Monoidal.μIso d.functor ((K).obj (X,q)) ((K).obj (Y,r))).symm ≪≫
      ?_)⟩
    exact ObjectProperty.isoMk _ (Functor.isoWhiskerRight (e Y r) (H X q).toFunctor ≪≫
      Functor.isoWhiskerLeft (V r) c ≪≫ Functor.isoWhiskerRight b (includeAt T (X ⊗ Y)) ≪≫
      (e _ _).symm)

end CatLib.RelativeSequence.ExteriorRight
