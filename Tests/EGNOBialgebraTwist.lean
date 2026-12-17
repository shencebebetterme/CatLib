/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:58:40 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.Twist

open CategoryTheory MonoidalCategory Functor.LaxMonoidal CatLib CatLib.FiniteModuleRep
open scoped TensorProduct

#check twistMonoidal
#check twistMonoidal_ε
#check twistMonoidal_μ_apply
#check twist_isFiberFunctor
#check exists_bijective_eval
#check tensorAction_ext
#check tripleAction_ext
#check exists_tensorator_unit
#check twist_cocycle_of_monoidal
#check exists_twist

#print axioms twistMonoidal
#print axioms twistMonoidal_ε
#print axioms twistMonoidal_μ_apply
#print axioms twist_isFiberFunctor
#print axioms exists_bijective_eval
#print axioms tensorAction_ext
#print axioms tripleAction_ext
#print axioms exists_tensorator_unit
#print axioms twist_cocycle_of_monoidal
#print axioms exists_twist

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Bialgebra k H]

example (J : (H ⊗[k] H)ˣ) (hJ : IsBialgebraTwist k J) :
    letI := twistMonoidal k H J hJ
    IsFiberFunctor k (forget k H) :=
  twist_isFiberFunctor k H J hJ

example [FiniteDimensional k H] (m : (forget k H).Monoidal)
    (hε : letI := m
      ε (forget k H) = 𝟙 _) :
    letI := m
    ∃! J : (H ⊗[k] H)ˣ, IsBialgebraTwist k J ∧
      ∀ (X Y : FiniteModuleRep k H) (t : X.V ⊗[k] Y.V),
        (μ (forget k H) X Y).hom t = X.tensorAction Y J.val t := by
  obtain ⟨J, hJ, h⟩ := exists_twist k H m hε
  exact ⟨J, ⟨hJ, h⟩, fun K hK => Units.ext (tensorAction_ext k H fun X Y =>
    LinearMap.ext fun t => (hK.2 X Y t).symm.trans (h X Y t))⟩
