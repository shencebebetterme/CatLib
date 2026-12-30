/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:02:11 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.BimoduleTower
public import CatLib.TensorCategory.Condensation.UnitBimodule
public import CatLib.TensorCategory.Module.AdjointBimodule
public import CatLib.TensorCategory.Module.SeparableReflection

/-! # Separability under a monoidal right adjoint

Suppose the projection formula holds and `R` preserves and reflects
coequalizers. Each algebra over the target lifts to a bimodule algebra
over `R(𝟙)`, by a fully faithful strong monoidal comparison. The
separability theorem for bimodules then tests preservation by `R`
on the tensor unit alone.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Limits IsSeparableAlgebraObject Bimodule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
  [a.IsMonoidal] [ProjectionFormula a] [PreservesColimitsOfShape WalkingParallelPair R]
  [ReflectsColimitsOfShape WalkingParallelPair R]

local notation "I" => Mon.trivial D
local notation "A" => R.mapMon.obj (I)
local notation "G" => Bimodule.map R (I) (I)
local notation "U" => Bimod.forget (A) (B := A)

include a

/-- Every `R(B)` is the underlying algebra of an endobimodule algebra
over `R(𝟙)` whose relative separability is equivalent to separability of
`B`, even when the induced algebra is not separable. -/
theorem exists_bimodule_algebra (B : Mon D) :
    ∃ M : Mon (Bimod (A) (A)), Nonempty (R.mapMon.obj B ≅ (U).mapMon.obj M) ∧
      (IsSeparableAlgebraObject M.X ↔ IsSeparableAlgebraObject B.X) := by
  obtain ⟨P, ⟨e⟩⟩ := exists_unitAlgebra D B
  let := mapMonoidalOfAdjoint a (I)
  let g := mapFullyFaithfulOfAdjoint a (I) (I)
  refine ⟨(G).mapMon.obj P,
    ⟨(R.mapMon.mapIso e).symm ≪≫ (mapForgetMonIso R (I)).app P⟩, ?_⟩
  exact (mapMon_iff (G) g P).trans
    ((forget_separable_iff P.X isSeparable_tensorUnit).symm.trans (monIso_iff e))

/-- The right adjoint reflects separability of associative algebras. -/
theorem separable_of_rightAdjoint (B : Mon D)
    (h : IsSeparableAlgebraObject (R.mapMon.obj B).X) :
    IsSeparableAlgebraObject B.X := by
  obtain ⟨M, ⟨e⟩, t⟩ := exists_bimodule_algebra a B
  exact t.mp (separable_of_forget M.X (of_monIso e h))

/-- An induced separable unit ensures preservation as well. -/
theorem rightAdjoint_separable_iff (base : IsSeparableAlgebraObject (A).X) (B : Mon D) :
    IsSeparableAlgebraObject (R.mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X := by
  obtain ⟨M, ⟨e⟩, t⟩ := exists_bimodule_algebra a B
  exact (monIso_iff e).trans ((forget_separable_iff M.X base).trans t)

/-- Preservation on all associative algebras can be tested on the tensor unit. -/
theorem rightAdjoint_preserves_separability_iff :
    (∀ B : Mon D, IsSeparableAlgebraObject B.X →
      IsSeparableAlgebraObject (R.mapMon.obj B).X) ↔
    IsSeparableAlgebraObject (A).X :=
  ⟨fun h => h (I) isSeparable_tensorUnit,
    fun h B => (rightAdjoint_separable_iff a h B).mpr⟩

end CatLib.TensorFunctor
