/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:08:31 +08:00
-/
import CatLib.FusionCategory.DominantExtensions

/-! # Condensation at the induced unit over any field -/

open CatLib CatLib.TensorFunctor CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)

local notation "A₀" => R.mapMon.obj (Mon.trivial D)
include a dom

example (B : CommMon D) :
    letI := laxBraidedRightAdjoint a
    (Under.post (X := B) R.mapCommMon).IsEquivalence :=
  dom.commMon_extensions (k := k) a B

example (base : IsSeparableAlgebraObject (A₀).X) (B : Mon D) :
    IsSeparableAlgebraObject (R.mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X :=
  dom.rightAdjoint_separable_iff (k := k) a base B

variable [F.Linear k]

example (base : IsSeparableAlgebraObject (A₀).X) (B : CommMon D)
    (T : ((connectedEtale k D).inverseImage (Under.forget B)).FullSubcategory) :
    letI := laxBraidedRightAdjoint a
    ((dom.connectedEtale_extensions (k := k) a base B).functor.obj T).obj.hom =
      R.mapCommMon.map T.obj.hom := rfl

example {B : D} [MonObj B] [IsCommMonObj B] {Y : C} [MonObj Y]
    (hy : IsConnectedEtaleAlgebraObject k Y) (g : R.mapMon.obj (Mon.mk B) ⟶ Mon.mk Y) :
    ∃ (Z : D) (_ : MonObj Z) (_ : IsConnectedEtaleAlgebraObject k Z)
      (f : Mon.mk B ⟶ Mon.mk Z) (i : R.mapMon.obj (Mon.mk Z) ≅ Mon.mk Y),
      R.mapMon.map f ≫ i.hom = g :=
  dom.lift_algebraMap a hy g
