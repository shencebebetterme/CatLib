/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:59:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityMass
public import CatLib.FusionCategory.Frobenius.ParityDivisibility

/-! # Divisibility for a module with a linking presentation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ModuleLink
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita LocalTrace LocalBlock
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {A C M : Type 1} [Category.{0} A] [Category.{0} C] [Category.{0} M]
    [MultifusionCategory ℂ A] [FusionCategory ℂ C] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [FiniteAbelianCategory ℂ M]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    (L : ModuleLink C M u v)

open scoped CatLib.Frobenius.Exchange.Full

/-- No parity extension is assumed here. For each simple module object
the exchange product on its entire block supplies one. -/
theorem divides_of_global (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T],
    Divisibility T) : L.Divides := by
  intro s J _
  let := L.baseLinear
  let := L.baseMonoidal
  let := L.image_simple J
  let := SimpleClass.fintype ℂ (Block u u)
  let t := simpleDoubleDualIso (C := Block u u) ℂ
  let a := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image J)).some
  rw [categoricalDimOfIso_equivalence ℂ s t L.base,diagonal_dimension u t,L.squaredNorm_eq J a]
  exact (Exchange.Full.data (L.image_block J)).divides global a

omit [FiniteAbelianCategory ℂ M] [Simple V] in
include L in
theorem base_fp :
    fusionGlobalFPDim (C := C) ℂ = fusionGlobalFPDim (C := Block u u) ℂ := by
  let := L.baseLinear
  let := L.baseMonoidal
  let : L.base.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact fusionGlobalFPDim_equivalence ℂ L.base

omit [FiniteAbelianCategory ℂ M] [Simple V] in
include L in
theorem base_pseudo (pu : IsPseudoUnitary C) : IsPseudoUnitary (Block u u) := by
  let := L.baseLinear
  let := L.baseMonoidal
  let := SimpleClass.fintype ℂ (Block u u)
  obtain ⟨s,h⟩ := pu
  refine ⟨simpleDoubleDualIso ℂ,?_⟩
  rw [← categoricalDimOfIso_equivalence ℂ s _ L.base,h,L.base_fp]

variable [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (n : Local.mass d = fusionGlobalFPDim (C := C) ℂ)

omit [Simple V] in
include irr ss hd n in
theorem end_fp (J : M) [Simple J] : letI := L.image_simple J
    fusionFPDim ℂ (blockEnd (L.image_block J)) = d J ^ 2 := by
  let := L.baseMonoidal
  let := L.image_simple J
  let : L.base.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨X,⟨a⟩⟩ := ModuleInternalHom.exists_rep (C := C) ℂ J J
  let e : L.base.functor.obj X ≅ blockEnd (L.image_block J) :=
    (block u u).isoMk (internalHomIso L a)
  rw [← fusionFPDim_iso ℂ e, fusionFPDim_map ℂ L.base.functor
    (fun Y Z => (Functor.Monoidal.μIso L.base.functor Y Z).symm)
    (Functor.Monoidal.εIso L.base.functor).symm,Local.internalEnd_fpDim hd irr ss n a]

include L irr ss hd n in
theorem fp_of_all (ordinary : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T],
    FPDivisibility T) (J : M) [Simple J] :
    IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J) := by
  let := L.image_simple J
  have h := Exchange.Full.fp_of_all (L.image_block J) ordinary
  rw [← L.base_fp,L.end_fp irr ss hd n,← div_pow] at h
  exact IsIntegral.of_pow (by decide : 0 < 2) h

include L irr ss hd n in
theorem fp_of_pseudo (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T],
    Divisibility T) (pu : IsPseudoUnitary C) (J : M) [Simple J] :
    IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J) := by
  let := L.image_simple J
  have h := Exchange.Full.fp_of_pseudo (L.image_block J) global (L.base_pseudo pu)
  rw [← L.base_fp,L.end_fp irr ss hd n,← div_pow] at h
  exact IsIntegral.of_pow (by decide : 0 < 2) h

open External

include irr ss in
theorem theorem1_2_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) :
    L.Divides ∧ (IsPseudoUnitary C → ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
      Local.mass d = fusionGlobalFPDim (C := C) ℂ →
      ∀ (J : M) [Simple J], IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J)) := by
  have g := Palcoux.divisibility_of_references eg pure sec inj
  exact ⟨L.divides_of_global g,fun pu _ hd n => L.fp_of_pseudo irr ss hd n g pu⟩

end CatLib.Frobenius.ModuleLink
