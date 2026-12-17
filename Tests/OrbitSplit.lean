/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:30:33 +08:00
-/
import CatLib.TwoCategory.Morita.OrbitSplit

/-! A dominant module functor gives an explicit condensation and separable
monad. The orbit of the tensor unit recovers the regular module. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction
open CatLib CatLib.TwoCategory ModCat

namespace OrbitSplitTests
universe v u w t
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {E : Type t} [Category.{v} E] [MultifusionCategory k E]
  {M N : ModCat.{v,u} k E} (f : M ⟶ N)

example (h : f.obj.toFunctor.EssSurj) :
    ∃ s : 𝟙 N ⟶ (rightAdjointData f).1 ≫ f,
      s ≫ (rightAdjointData f).2.counit = 𝟙 (𝟙 N) :=
  ⟨(separableOfEssSurj f h).section_, (separableOfEssSurj f h).section_counit⟩

example (h : IsDominant f.obj.toFunctor) : Condensation M N :=
  (separableOfDominant f h).toCondensation

example (h : IsDominant f.obj.toFunctor) : SeparableMonad (f ≫ (rightAdjointData f).1) :=
  (separableOfDominant f h).toSeparableMonad

section
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u) [Category.{v} C] [MultifusionCategory k C]

def regularUnit :
    SeparableAdjunction (orbitMap (regular k C) (𝟙_ C))
      (rightAdjointData (orbitMap (regular k C) (𝟙_ C))).1 := by
  let e (y : C) : y ⊗ 𝟙_ C ≅ y := ρ_ y
  exact actionSeparable (regular k C) (𝟙_ C) ⟨fun y => ⟨y, ⟨e y⟩⟩⟩

end
end OrbitSplitTests

#print axioms ModCat.epiImage_of_dominant
#print axioms ModCat.epiCounitOfDominant
#print axioms ModCat.separableOfDominant
#print axioms ModCat.separableOfEssSurj
#print axioms ModCat.orbitSeparable
#print axioms ModCat.orbitMapIso
#print axioms ModCat.actionSeparable
#print axioms OrbitSplitTests.regularUnit
