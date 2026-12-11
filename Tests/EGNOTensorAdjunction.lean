import CatLib.CategoryTheory.Abelian.TensorAdjunction

open CategoryTheory CatLib.FiniteEilenbergWatts
open scoped ModuleCat

universe u v

variable (k : Type v) [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]

example (F : FGModuleCat.{u} A ⥤ FGModuleCat.{v} k) [F.Additive] [F.Linear k] :
    letI : IsNoetherianRing A := IsNoetherianRing.of_finite k A
    TensorRepresentable F k ↔ F.IsLeftAdjoint :=
  tensorRepresentable_iff_isLeftAdjoint k F

#print axioms tensorRepresentable_iff_isLeftAdjoint
