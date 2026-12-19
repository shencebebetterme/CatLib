/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:26:01 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularCounterexample
public import CatLib.FusionCategory.SuperWitt.OddLineLabels
public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.FusionCategory.Deligne.FactorExtension
public import CatLib.TensorCategory.Factorization.Properties

/-! # An exact sequence distinguishing the comparison formulas -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ActionObstruction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
open ClosedSimpleClasses FiniteFactorization
attribute [local instance] ClosedSimpleClasses.ExactFactorization.inclusion ClosedSimpleClasses.fusionCategory
attribute [local instance] regularLinearModuleCategory
variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (v+1)} [CategoryTheory.Category.{v} B] [FusionCategory k B] [Fintype (SimpleClass B)]
set_option quotPrecheck false
local notation "A" => (⊤ : ClosedSimpleClasses k B)
local notation "C₀" => ClosedSimpleClasses.trivial (C := B) k

omit [CharZero k] in
/-- Use the whole category for the kernel, the unit subcategory
for the quotient, and the regular action on the kernel. -/
theorem whole_kernel (a b : SimpleClass B) (h : a ≠ b) :
    ∃ (T : DeligneTensorProduct.{v,v+1} k (C₀).Category (A).Category B)
      (X : Extension (k := k) (A).Category T),
      X.middle = B ∧ Distinguishes X := by
  have e : (A).ExactFactorization (C₀) := by
    refine ⟨?_,fun _ _ y => y⟩
    intro i
    let u : i.rep ≅ i.rep ⊗ (fusionUnitClass (C := B) k).rep :=
      (ρ_ i.rep).symm ≪≫ tensorIso (Iso.refl _) (fusionUnitClassRepIso k).symm
    exact ⟨i,_,True.intro,(C₀).unit,Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨u.hom,fun z => id_nonzero i.rep (by simpa [z] using u.hom_inv_id.symm)⟩⟩
  have f : Exact (k := k) (A).property.ι (C₀).property.ι :=
    exact_of_product e.product.swap (fun _ _ => ⟨Iso.refl _⟩)
  let X := representative f.product (A).property.ι f.regular_exact f.regular_quotient
  let r := (A).simpleEquiv.symm
  refine ⟨f.product,X,rfl,regular_separates X (r ⟨a,True.intro⟩) (r ⟨b,True.intro⟩) ?_⟩
  exact fun eq => h (congrArg Subtype.val (r.injective eq))

variable (k)
local notation "M" => (⊤ : ClosedSimpleClasses k (SVec k)).Category
local notation "U" => (ClosedSimpleClasses.trivial (C := SVec k) k).Category

/-- The grading by parity already distinguishes the two readings of
the comparison arrows in Etingof–Gelaki 3.6. The braiding is unused. -/
theorem parity :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := SVec k)
    letI := Fintype.ofFinite (SimpleClass (SVec k))
    ∃ (T : DeligneTensorProduct.{v,v+1} k (U) (M) (SVec k))
      (X : Extension (k := k) (M) T), X.middle = SVec k ∧ Distinguishes X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := SVec k)
  let := Fintype.ofFinite (SimpleClass (SVec k))
  let := SVec.oddLine_simple k
  let := FusionCategory.simpleUnit (C := SVec k) k
  apply whole_kernel (k := k) (SimpleClass.of (SVec.oddLine k)) (SimpleClass.of (𝟙_ (SVec k)))
  exact fun e => SVec.oddLine_not_unit k (SimpleClass.of_eq_iff.mp e)

end CatLib.RelativeSequence.ActionObstruction
