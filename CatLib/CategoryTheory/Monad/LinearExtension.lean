/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:23:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.ExtendAlongFree
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras

/-! # Additivity and linearity of extension along the free-algebra functor -/

@[expose] public section
noncomputable section
namespace CatLib.FunctorMonadAction
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {T : Monad C} [(T : C ⥤ C).Additive] {F : C ⥤ D} [F.Additive]
    (s : FunctorMonadAction T F) [HasCoequalizers D]

instance : s.extension.Additive where
  map_add {M N} f g := by
    apply (cancel_epi (s.quotient M)).mp
    change _ ≫ s.map (f + g) = _ ≫ (s.map f + s.map g)
    rw [s.quotient_map, Preadditive.comp_add, s.quotient_map, s.quotient_map]
    change F.map (f.f + g.f) ≫ s.quotient N = _
    rw [F.map_add, Preadditive.add_comp]

instance (k : Type*) [Semiring k] [Linear k C] [Linear k D] [(T : C ⥤ C).Linear k] [F.Linear k] :
    s.extension.Linear k where
  map_smul {M N} f r := by
    apply (cancel_epi (s.quotient M)).mp
    change _ ≫ s.map (r • f) = _ ≫ (r • s.map f)
    rw [s.quotient_map, Linear.comp_smul, s.quotient_map]
    change F.map (r • f.f) ≫ s.quotient N = _
    rw [F.map_smul, Linear.smul_comp]

end CatLib.FunctorMonadAction

