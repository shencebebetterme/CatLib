/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:15:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityUniform
public import CatLib.FusionCategory.Frobenius.LocalTracePseudoUnitary

/-! # Simultaneous realization of the identities in (9.4) -/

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


open Exchange.Full
open scoped CatLib.Frobenius.Exchange.Full
attribute [local instance] FusionGrading.neutralFusionCategory

variable [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (n : Local.mass d = fusionGlobalFPDim (C := C) ℂ)

include irr ss hd n in
/-- A single graded category works simultaneously for every simple in M.
Choose any simple to define its support, then use independence of that choice. -/
theorem gradedCorner : L.HasGradedCorner d := by
  obtain ⟨j⟩ := (inferInstance : Nonempty (SimpleClass M))
  let := L.image_simple j.rep
  let hj := L.image_block j.rep
  let D := (data hj).admissible
  let G := D.grading
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Block u u)
  let := SimpleClass.fintype ℂ (G.Component 1)
  refine ⟨D.Total,inferInstance,inferInstance,inferInstance,G,simpleDoubleDualIso ℂ,
    simpleDoubleDualIso ℂ,?_,?_,?_⟩
  · let := L.baseLinear
    let := L.baseMonoidal
    rw [categoricalDimOfIso_equivalence ℂ _ (simpleDoubleDualIso ℂ) L.base]
    exact neutral_cat hj _ _
  · rw [G.globalFPDim_neutral_eq,L.base_fp]
    exact neutral_fp hj
  · intro J _
    let := L.image_simple J
    let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image J)).some
    have a := realizes_all hj (L.image_block J) s
    rw [← L.squaredNorm_eq J s,L.end_fp irr ss hd n] at a
    exact a

include irr ss hd n in
theorem equation9_5 (pu : IsPseudoUnitary C) (J : M) [Simple J] :
    L.squaredNorm J = ((d J ^ 2 : ℝ) : ℂ) :=
  L.squaredNorm_of_corner (L.gradedCorner irr ss hd n) pu J

end CatLib.Frobenius.ModuleLink
