/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:27:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualDensity
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.TensorCategory.FiniteTensor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Categorical double duality for fusion categories

The canonical tensor functor sends `X` to translation `m ↦ X ⊙ m`. For a
nonzero semisimple module category it is an equivalence. The internal identity
splits off a copy of the tensor unit in `[s,s]` for any nonzero `s`.
See EGNO, *Tensor Categories*, Theorem 7.12.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FusionCategory k C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- For nonzero `s`, the internal identity `𝟙 → [s,s]` exhibits the tensor
unit as a summand of the internal End object. -/
def ModuleInternalHom.identityRetract {s : M} {A : C} (h : ModuleInternalHom C s s A)
    (nz : ¬ IsZero s) : Retract (𝟙_ C) A := by
  let : (actionRight C s).Additive := Functor.additive_of_preserves_binary_products _
  have hi : h.identity ≠ 0 := by
    intro zero
    apply nz
    apply (IsZero.iff_id_eq_zero s).mpr
    have ev := h.identity_eval
    rw [zero, show (0 : 𝟙_ C ⟶ A) ⊵ₗ s = 0 from (actionRight C s).map_zero .., zero_comp] at ev
    rw [← (λₗ[C] s).inv_hom_id, ← ev, comp_zero]
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let := mono_of_nonzero_from_simple hi
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let := injective_of_projective (𝟙_ C)
  exact ⟨h.identity, Injective.factorThru (𝟙 _) h.identity, Injective.comp_factorThru ..⟩

/-- For a nonzero semisimple module category over fusion `C`, the action
`C → Fun_{Fun_C(M,M)}(M,M)` is a linear strong monoidal equivalence.
The proof works over any field and allows decomposable module categories. -/
theorem DualModuleCategory.doubleDualIsEquivalence (ss : ∀ m : M, IsFiniteSemisimple m)
    (s : M) (nz : ¬ IsZero s) : (doubleDualAction k C M).IsEquivalence := by
  let h := ModuleInternalHom.fusionWitness (C := C) k s
  let H := ModuleInternalHom.moduleFunctor h
  let (m : M) : Projective m := projective_of_semisimple ss m
  let T : RightExactModuleFunctor C M C k := ⟨H, ⟨(exact_of_all_projective (ModuleInternalHom.functor h)).2,
    ModuleInternalHom.target_linear h k⟩⟩
  exact doubleDualIsEquivalenceOfRetract T s ((h s).identityRetract k nz)

end CatLib
