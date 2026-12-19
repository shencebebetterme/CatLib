/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:32:28 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TargetPairs
public import CatLib.TensorCategory.RelativeSequence.SliceQuotient

/-! # Exactness and kernel membership in the Deligne presentation -/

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
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

variable {B : Type*} [Category.{v} B] [FiniteTensorCategory k B]

/-- In (5) the action functor is exact, and its values are exact functors. -/
theorem functor_exact [MonoidalLeftAction B N] [LinearModuleCategory B N k] :
    PreservesFiniteLimits (action B T) ∧ PreservesFiniteColimits (action B T) ∧
      ∀ X : B, PreservesFiniteLimits ((action B T).obj X).obj := by
  let := ProjectiveEvaluation.abelian k M N
  obtain ⟨P,_,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let E := ProjectiveEvaluation.ev k N P
  let := ProjectiveEvaluation.reflects k (N := N) P p
  let := (ProjectiveEvaluation.adj k N P).isRightAdjoint
  let : PreservesFiniteLimits (action B T ⋙ E) :=
    inferInstanceAs (PreservesFiniteLimits (actionRight B ((slice T).obj P)))
  let : PreservesFiniteColimits (action B T ⋙ E) :=
    inferInstanceAs (PreservesFiniteColimits (actionRight B ((slice T).obj P)))
  refine ⟨preservesFiniteLimits_of_reflects_of_preserves _ E,
    preservesFiniteColimits_of_reflects_of_preserves _ E,?_⟩
  intro X
  let : PreservesFiniteLimits (slice T) := T.preservesFiniteLimits_right _
  let := (actionLeft_exact (M := N) X).1
  exact inferInstanceAs (PreservesFiniteLimits (slice T ⋙ actionLeft N X))

theorem exact_of_monoidal :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    PreservesFiniteLimits F := by
  let := rightAction T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  let : PreservesFiniteLimits (F ⋙ restriction T) := (functor_exact (B := B) T).1
  exact preservesFiniteLimits_of_reflects_of_preserves F (restriction T)

variable [IsAlgClosed k] {D U : Type*} [Category.{v} D] [Category.{v} U]
    [Abelian D] [Linear k D] [Abelian U] [Linear k U]
    (G : D ≌ RightExactLinearFunctor k M M)
    (S : DeligneTensorProduct.{v,v+1} k C D U)
    (d : U ≌ RightExactLinearFunctor k M N)
    (w : S.tensor.obj ⋙ d.functor ≅ RexExterior.exterior T G)

include w in
/-- The pointwise test used to define the kernel picks out precisely
the objects 𝟙 ⊠ q in the original Deligne target. -/
theorem slice_iff (Y : U) :
    OnSlice T (d.functor.obj Y) ↔ ∃ q : D, Nonempty (S.tensor.obj.obj (𝟙_ C,q) ≅ Y) := by
  rw [onSlice_iff]
  constructor
  · rintro ⟨H,⟨a⟩⟩
    let q := G.inverse.obj H
    let b := Functor.isoWhiskerRight ((rightExactLinear k M M).ι.mapIso (G.counitIso.app H)) (slice T)
    exact ⟨q,⟨d.fullyFaithfulFunctor.preimageIso (w.app (𝟙_ C,q) ≪≫
      ObjectProperty.isoMk _ (b ≪≫ a))⟩⟩
  · rintro ⟨q,⟨b⟩⟩
    exact ⟨G.functor.obj q,⟨(rightExactLinear k M N).ι.mapIso
      ((w.app (𝟙_ C,q)).symm ≪≫ d.functor.mapIso b)⟩⟩

end CatLib.RelativeSequence.ExteriorRight
