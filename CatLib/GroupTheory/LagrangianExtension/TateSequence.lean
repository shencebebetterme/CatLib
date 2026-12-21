/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:59:33 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.KernelSwap

/-! # Theorem 3.4.7 with its natural and pointwise endpoints distinguished -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt AbelianThreeCocycle Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]
attribute [local instance] rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false
open QuadraticSign SwapCohomology

def projectSwap (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    selfDualExt k B →* Swap k B :=
  ((pointwise k B).toAddMonoidHom.comp (tate k B)).toMultiplicative

theorem projectSwap_surjective : Function.Surjective (projectSwap k B) := by
  intro x
  obtain ⟨a,h⟩ := tate_surjective ((pointwise k B).symm x.toAdd)
  exact ⟨a.toMul,congrArg ofAdd ((congrArg (pointwise k B) h).trans
    ((pointwise k B).apply_symm_apply _))⟩

theorem projectSwap_ker : (projectSwap k B).ker = (forget k B).range := by
  apply SetLike.ext
  intro a
  change pointwise k B (tate k B (Additive.ofMul a)) = 0 ↔ _
  rw [map_eq_zero_iff _ (pointwise k B).injective,← tate_exact]
  rfl

/-- Davydov–Simmons 3.4.7, pointwise. Only the final change of coordinates uses
a non-natural isomorphism. The natural surjection is given by `SelfDualExt.tate`. -/
theorem swap_exact :
    Function.Injective (includeSwap k B) ∧
    (includeSwap k B).range = (forget k B).ker ∧
    (forget k B).range = (projectSwap k B).ker ∧
    Function.Surjective (projectSwap k B) := by
  refine ⟨fun _ _ h => (kernelSwap k B).symm.injective (Subtype.ext h),?_,
    projectSwap_ker.symm,projectSwap_surjective⟩
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ((kernelSwap k B).symm y).property
  · intro h
    let y : K k B := ⟨x,h⟩
    exact ⟨kernelSwap k B y,congrArg Subtype.val ((kernelSwap k B).symm_apply_apply y)⟩

end CatLib.LagrangianExtension
