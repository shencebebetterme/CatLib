/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:05:37 +08:00
-/
import CatLib.TensorCategory.Dominance.Separability

/-! # No braiding or semisimplicity in the bimodule comparison -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory Limits

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
  [a.IsMonoidal] [TensorFunctor.ProjectionFormula a]
  [PreservesColimitsOfShape WalkingParallelPair R]
  [ReflectsColimitsOfShape WalkingParallelPair R]

include a

example {A B E : Mon D} (P : Bimod A B) (Q : Bimod B E) :
    IsIso (CatLib.Bimodule.imageTensorHom R P Q) :=
  CatLib.Bimodule.imageTensorHom_isIso a P Q

example (A B : Mon D) : (CatLib.Bimodule.map R A B).FullyFaithful :=
  CatLib.Bimodule.mapFullyFaithfulOfAdjoint a A B

example (B : Mon D) (h : IsSeparableAlgebraObject (R.mapMon.obj B).X) :
    IsSeparableAlgebraObject B.X :=
  TensorFunctor.separable_of_rightAdjoint a B h

end

section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)

include a dom

example (A : Mon D) : (CatLib.Bimodule.map R A A).Monoidal :=
  dom.bimoduleImageMonoidal (k := k) a A

example (A B : Mon D) : (CatLib.Bimodule.map R A B).FullyFaithful :=
  dom.bimoduleFullyFaithful (k := k) a A B

example (base : IsSeparableAlgebraObject (R.mapMon.obj (Mon.trivial D)).X) (B : Mon D) :
    IsSeparableAlgebraObject (R.mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X :=
  dom.rightAdjoint_separable_iff (k := k) a base B

example :
    (∀ B : Mon D, IsSeparableAlgebraObject B.X →
      IsSeparableAlgebraObject (R.mapMon.obj B).X) ↔
    IsSeparableAlgebraObject (R.mapMon.obj (Mon.trivial D)).X :=
  dom.rightAdjoint_preserves_separability_iff (k := k) a

end
