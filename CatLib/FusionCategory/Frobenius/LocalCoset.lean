/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:34:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalDivisibility

/-! # Right cosets and the integral case of local divisibility (§10.3)
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

attribute [local instance] ClosedSimpleClasses.fusionCategory
open scoped CatLib.SerreSubcategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (E : ClosedSimpleClasses ℂ C)

/-- The mass formula (10.2), its sharp lower bound and the dimension formula (10.3).
Here the component is the orbit for left multiplication, hence a right coset. -/
theorem right_coset (X : C) [Simple X] :
    let := regularLinearModuleCategory (C := C) ℂ
    let := RestrictAction.action E.property.ι C
    let := restriction_linear (M := C) E
    let P := orbit E.Category X
    let := fullSubcategoryAction P (stable E.Category X)
    ∀ [Fintype (SimpleClass P.FullSubcategory)] (t : P.FullSubcategory → ℝ),
      IsModuleFPDimension (C := E.Category) ℂ t → mass t = E.fpDim →
      let L := mass (fun K : P.FullSubcategory => fusionFPDim ℂ K.obj)
      L = E.fpDim * fusionFPDim ℂ X ^ 2 / fusionFPDim ℂ (E.supportedPart (X ⊗ Xᘁ)).obj ∧
      E.fpDim ≤ L ∧ (L = E.fpDim ↔ generated (X ⊗ Xᘁ) ≤ E) ∧
      ∀ K, t K = Real.sqrt (E.fpDim / L) * fusionFPDim ℂ K.obj := by
  intro reg act lin P actP _ t ht nt
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  have ss := IsMultifusionCategory.semisimple (k := ℂ) (C := C)
  have n := (fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))).symm
  have a := ModuleInternalHom.regular X X
  have r := proposition10_1 E (regular_vector C) (regular_ind C) ss n X a t ht nt
  have f := r.mass_formula
  rw [internalEnd_fpDim (regular_vector C) (regular_ind C) ss n a] at f
  exact ⟨f,r.mass_ge,r.mass_eq.symm,r.dimension⟩

/-- Integrality descends to the local subcategory, including its global dimension. -/
theorem integral_subcategory (h : IsIntegralFusion (C := C) ℂ) :
    IsIntegralFusion (C := E.Category) ℂ ∧ IsWeaklyIntegralFusion (C := E.Category) ℂ := by
  have hi : IsIntegralFusion (C := E.Category) ℂ := by
    intro X
    rw [E.fpDim_obj]
    exact h X.obj
  let := SimpleClass.fintype ℂ E.Category
  refine ⟨hi,?_⟩
  choose n hn using hi
  refine ⟨∑ i : SimpleClass E.Category, (n i.rep)^2,?_⟩
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass E.Category)),Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hn,Int.cast_pow]; rfl

section
variable {B : Type 1} [Category.{0} B] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
    (D : ClosedSimpleClasses ℂ B)

/-- The local quotient is an ordinary integer if the ambient category is integral. -/
theorem integer_quotient (X : B) [Simple X] (mem : D.property (X ⊗ (Xᘁ : B)))
    (h : IsIntegralFusion (C := B) ℂ) (strong : StrongFrobenius D.Category) :
    ∃ z : ℤ, D.fpDim / fusionFPDim ℂ X = z := by
  have hi := regular_fp D X mem strong
  obtain ⟨a,ha⟩ := (integral_subcategory D h).2
  change D.fpDim = _ at ha
  obtain ⟨b,hb⟩ := h X
  rw [ha,hb] at hi ⊢
  have hq : IsIntegral ℤ ((a : ℚ) / b) :=
    (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using hi)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (z : ℚ) = a / (b : ℚ) at hz
  exact ⟨z,by exact_mod_cast hz.symm⟩

/-- The integral case via the two explicit inputs to the existing pseudo-unitary
strong Frobenius theorem. Only the chosen local subcategory needs odd products. -/
theorem integer_quotient_of_oddProducts (X : B) [Simple X] (mem : D.property (X ⊗ (Xᘁ : B)))
    (h : IsIntegralFusion (C := B) ℂ) (odd : HasOddProducts D.Category)
    (div : ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A], Divisibility A) :
    ∃ z : ℤ, D.fpDim / fusionFPDim ℂ X = z := by
  let := SimpleClass.fintype ℂ D.Category
  exact integer_quotient D X mem h (odd.strong_of_pseudoUnitary div
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (integral_subcategory D h).2))
end

end CatLib.Frobenius.Local
