/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:20:54 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.FreeTarget
public import CatLib.TensorCategory.RelativeSequence.IndexRealization
public import CatLib.TensorCategory.ImageDimension

/-! # Exactness from dominance of the original functor -/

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
open MonoidalOpposite FiniteTensorCategory

theorem dominant_iff {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (F : A ⥤ B) (G : B ⥤ E) [G.IsEquivalence] :
    IsDominant (F ⋙ G) ↔ IsDominant F := by
  constructor
  · intro h
    exact h.comp_equivalence_iso ((Functor.associator F G G.asEquivalence.inverse) ≪≫
      Functor.isoWhiskerLeft F G.asEquivalence.unitIso.symm ≪≫ F.rightUnitor)
  · exact fun h => h.comp_equivalence_iso (G := G) (Iso.refl _)

variable {k : Type v} [Field k] {C M : Type*} {N : Type (v+1)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

theorem restriction_linear :
    letI := rightAction T
    letI := additive T
    letI := linear T
    (restriction T).Linear k := by
  let := rightAction T
  let := additive T
  let := linear T
  constructor
  intro X Y f r
  rfl

variable [IsAlgClosed k] {A B : Type*} [Category.{v} A] [Category.{v} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]

/-- Theorem 3.4 and the index-gap refinement, testing dominance
on F itself in the category of equivariant endofunctors. -/
theorem exactness (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m) :
    letI := rightAction T
    letI := additive T
    letI := linear T
    ∀ (F : B ⥤ DualModuleCategory Cᴹᵒᵖ N k) [F.Monoidal] [F.Linear k] [PreservesFiniteColimits F],
    letI := RestrictAction.action F N
    letI := RestrictAction.linear_of_endofunctors F
    (letI := RestrictAction.action i N
     (slice T).LeftLinear A) →
    (IsExact i T ↔ IsDominant F ∧ globalFPDim k B = globalFPDim k A * globalFPDim k C) ∧
    (IsExact i T ↔ IsDominant F ∧
      globalFPDim k B / (globalFPDim k A * globalFPDim k C) < 2) := by
  let := rightAction T
  let := additive T
  let := linear T
  intro F _ _ _
  let := RestrictAction.action F N
  let := RestrictAction.linear_of_endofunctors F
  intro j
  have tr := (canonical T i F j).2
  have d : IsDominant (action B T) ↔ IsDominant F := dominant_iff F (restriction T)
  have u (L : A) : Nonempty (slice T ⋙ actionLeft N (i.obj L) ≅ actionLeft M L ⋙ slice T) := by
    let := RestrictAction.action i N
    let := j
    exact ⟨NatIso.ofComponents (fun m => Functor.LeftLinear.μₗIso (slice T) L m)
      (fun f => μₗ_naturality_right (slice T) L f)⟩
  rw [← d]
  exact ⟨tr.extends_action.exact_iff_dominant_dimension u ta nz,tr.exact_iff_index_lt_two ta nz⟩

end CatLib.RelativeSequence.ExteriorRight
