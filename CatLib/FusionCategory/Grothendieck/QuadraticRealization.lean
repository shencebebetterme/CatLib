/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankTwo.QuadraticAlgebra
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv

/-! # Recognizing quadratic Grothendieck rings -/

@[expose] public section

noncomputable section
open CategoryTheory
open scoped Classical
namespace CatLib.RankTwo

/-- If the unit and a simple `X` exhaust the simple classes and `[X]² = 1 + n[X]`,
the generator of the quadratic based ring `K n` maps to `[X]`. -/
theorem realization_of_simple_square (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    [Fintype (SimpleClass C)] (X : C) [Simple X] (n : ℕ)
    (hdiff : SimpleClass.of X ≠ fusionUnitClass k)
    (hall : ∀ i : SimpleClass C, i = fusionUnitClass k ∨ i = SimpleClass.of X)
    (hsq : GrothendieckRing.of X * GrothendieckRing.of X = 1 + (n : ℤ) • GrothendieckRing.of X) :
    ∃ f : K n ≃+* GrothendieckRing C, f QuadraticAlgebra.omega = GrothendieckRing.of X := by
  let := FusionCategory.ofExisting k C
  let g := grothendieckFusionEquiv (C := C) k
  have hX : g (GrothendieckRing.of X) = fusionClassBasis k (SimpleClass.of X) := by
    rw [grothendieckFusionEquiv_of, ← fusionObjectClass_iso k (SimpleClass.repOfIso X),
      fusionObjectClass_rep]
  let B := fusionClassBasis (C := C) k
  let x := SimpleClass.of X
  have hm : B x * B x = 1 + (n : ℤ) • B x := by
    change fusionClassBasis k (SimpleClass.of X) * fusionClassBasis k (SimpleClass.of X) = _
    simpa only [map_mul, map_add, map_one, map_zsmul, hX] using congrArg g hsq
  obtain ⟨f, hf⟩ := equiv_of_square (A := fusionMatrixAlgebra (C := C) k) B
    (fusionUnitClass (C := C) k) (SimpleClass.of X) hdiff hall (fusionClassBasis_unit (C := C) k) n hm
  refine ⟨f.trans g.symm, ?_⟩
  apply g.injective
  simpa only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, hX] using hf

end CatLib.RankTwo
