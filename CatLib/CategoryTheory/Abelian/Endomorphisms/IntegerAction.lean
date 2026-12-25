/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:27:37 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.IntegerArrow
public import CatLib.CategoryTheory.Abelian.Endomorphisms.ModuleActions
public import CatLib.CategoryTheory.Linear.Copower.Presentation
public import CatLib.CategoryTheory.Linear.Copower.Preservation

/-! # Failure of cofree evaluation with the full module action

The arrow category is acted on by all abelian groups. The forgetful
functor, its right adjoint and the exact projection are module functors,
as required by Davydov's definition of linearity in §2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w


namespace IntegerArrow
open CommaExact MonoidalCategory
open scoped ModuleCat

local instance baseLinear : Linear ℤ Base := ModuleCat.instLinear

/-- The scalar structure on modules and the intrinsic integer action
on additive morphism groups agree. -/
local instance linearInt {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℤ C] [Linear ℤ D]
    (F : C ⥤ D) [F.Additive] : F.Linear ℤ where
  map_smul {X Y} f r := by
    exact (congrArg F.map (int_smul_eq_zsmul (Linear.homModule (R := ℤ) X Y) r f)).trans
      ((F.mapAddHom.map_zsmul r f).trans
        (int_smul_eq_zsmul (Linear.homModule (R := ℤ) _ _) r (F.map f)).symm)

def system : Copower.System ℤ Arrows := Copower.presented ℤ Arrows

scoped instance action : MonoidalLeftAction Base Arrows := system.action

def generators : Copower.Generators ℤ Arrows := system.generators

scoped instance forgetLinear : forget.LeftLinear Base := by
  have := hypotheses.2.2.1
  exact Copower.leftLinear generators (Copower.standard ℤ) forget

scoped instance rightLinear : right.LeftLinear Base :=
  Copower.leftLinear (Copower.standard ℤ) generators right

scoped instance leftLinear : left.LeftLinear Base := by
  have := hypotheses.2.2.2.2.1
  exact Copower.leftLinear generators (Copower.standard ℤ) left

/-- The three module-functor structures and all the exactness conditions
hold, but the centralizing projection at `E` still has no extension. -/
theorem module_counterexample :
    Nonempty (forget.LeftLinear Base) ∧ Nonempty (right.LeftLinear Base) ∧
    Nonempty (left.LeftLinear Base) ∧ forget.Faithful ∧ (∀ X, Mono (adj.unit.app X)) ∧
    PreservesFiniteLimits left ∧ Function.Injective (evaluation ℤ left E) ∧
    ¬ Function.Surjective (evaluation ℤ left E) :=
  ⟨⟨forgetLinear⟩, ⟨rightLinear⟩, ⟨leftLinear⟩, inferInstance, counterexample.1, inferInstance,
    injective, counterexample.2⟩

/-- The paper's monic-unit convention does not imply that this
cofree object is a coseparator in the usual categorical sense. -/
theorem not_coseparator : ¬ IsCoseparator E := by
  let Z := Gluing.target rationalize P
  have z (f : Z ⟶ E) : f = 0 := by
    have e : Subsingleton (forget.obj Z ⟶ P) := by
      constructor
      intro g h
      apply biprod.hom_ext'
      · exact (no_dual _).trans (no_dual _).symm
      · exact (Limits.isZero_zero Base).eq_of_src _ _
    exact (adj.homEquiv Z P).symm.injective (e.elim _ _)
  intro sep
  have h : 𝟙 Z = 0 := by
    apply (isCoseparator_def E).mp sep
    intro f
    rw [z f, zero_comp, comp_zero]
  exact nonzero (congrArg (fun f => f.left) h)

end IntegerArrow
end CatLib.Endomorphisms
