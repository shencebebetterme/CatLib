/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:35:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.Dimension.Normalization

/-! # A commuting action scales a module dimension by FP dimension -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace ModuleWeight
open GrothendieckRing

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]

/-- An additive nonnegative character on objects is the FP dimension. -/
theorem character (r : C → ℝ) (iso : ∀ {X Y}, (X ≅ Y) → r X = r Y)
    (add : ∀ S : ShortComplex C, S.ShortExact → r S.X₂ = r S.X₁ + r S.X₃)
    (mul : ∀ X Y, r (X ⊗ Y) = r X * r Y) (one : r (𝟙_ C) = 1)
    (nn : ∀ X, 0 ≤ r X) (X : C) : r X = fpDim k X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let χ : GrothendieckRing C →+* ℂ := GrothendieckRing.lift (fun Y => (r Y : ℂ))
    (fun e => congrArg Complex.ofReal (iso e))
    (fun S h => by rw [add S h,Complex.ofReal_add])
    (fun Y Z => by rw [mul,Complex.ofReal_mul])
    (by rw [one,Complex.ofReal_one])
  have val (Y : C) : χ (of Y) = (r Y : ℂ) := GrothendieckRing.lift_of ..
  apply Complex.ofReal_injective
  rw [← val,fpDim_eq_dimensionCharacter]
  apply (compositionPositiveBasis k).eq_fpDim_of_nonnegative
    (compositionPositiveBasis_isUnital k) (compositionPositiveBasis_isTransitive k)
  intro i
  refine ⟨r i.rep,nn _,?_⟩
  change χ (compositionBasis k i) = _
  rw [compositionBasis_apply,val]

variable {k} {B M : Type*} [Category* B] [FiniteTensorCategory k B] [Category* M]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [MonoidalLeftAction B M] [LinearModuleCategory B M k]
    {d : M → ℝ} (b : Positive k B d)

include b in
theorem scalar (tr : TransitiveAction B M) (R : M ⥤ M) [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (comm : ∀ X : B, ∀ m : M, Nonempty (R.obj (X ⊙ₗ m) ≅ X ⊙ₗ R.obj m)) :
    ∃ c : ℝ, ∀ m, d (R.obj m) = c * d m := by
  refine proportional (w := fun m => d (R.obj m)) ?_ b tr
  exact ⟨fun e => b.iso (R.mapIso e),fun z => b.zero (R.map_isZero z),
    fun S h => b.le _ (h.map_of_exact R),
    fun X m => (b.iso (comm X m).some).trans (b.act X _)⟩

include b in
theorem commuting (tr : TransitiveAction B M) (F : C ⥤ M) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (lift : ∀ Y : C, ∃ R : M ⥤ M, R.Additive ∧ PreservesFiniteLimits R ∧
      PreservesFiniteColimits R ∧
      (∀ X : B, ∀ m : M, Nonempty (R.obj (X ⊙ₗ m) ≅ X ⊙ₗ R.obj m)) ∧
      ∀ X, Nonempty (R.obj (F.obj X) ≅ F.obj (X ⊗ Y))) (X : C) :
    d (F.obj X) = fpDim k X * d (F.obj (𝟙_ C)) := by
  have scales (Y : C) : ∃ c : ℝ, ∀ Z, d (F.obj (Z ⊗ Y)) = c * d (F.obj Z) := by
    obtain ⟨R,a,l,col,h,g⟩ := lift Y
    obtain ⟨c,hc⟩ := scalar b tr R h
    exact ⟨c,fun Z => (b.iso (g Z).some.symm).trans (hc (F.obj Z))⟩
  choose r hr using scales
  have eq (Y) : d (F.obj Y) = r Y * d (F.obj (𝟙_ C)) :=
    (b.iso (F.mapIso (λ_ Y).symm)).trans (hr Y _)
  rw [eq X]
  by_cases z : IsZero (F.obj (𝟙_ C))
  · rw [b.zero z,mul_zero,mul_zero]
  have pos := b.pos z
  congr 1
  apply character k r
  · intro Y Z e
    apply mul_right_cancel₀ pos.ne'
    rw [← eq,← eq,b.iso (F.mapIso e)]
  · intro S h
    apply mul_right_cancel₀ pos.ne'
    rw [add_mul,← eq,← eq,← eq]
    exact b.add _ (h.map_of_exact F)
  · intro Y Z
    apply mul_right_cancel₀ pos.ne'
    rw [← eq,hr,mul_comm (r Y),mul_assoc,← eq]
  · apply mul_right_cancel₀ pos.ne'
    rw [← eq,one_mul]
  · intro Y
    apply nonneg_of_mul_nonneg_left _ pos
    rw [← eq]
    by_cases e : IsZero (F.obj Y)
    · exact (b.zero e).ge
    exact (b.pos e).le

end ModuleWeight
end CatLib
