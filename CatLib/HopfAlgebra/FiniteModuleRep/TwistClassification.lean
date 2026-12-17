/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:58:12 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistIsomorphism
public import CatLib.HopfAlgebra.FiniteModuleRep.Twist
public import CatLib.HopfAlgebra.FiniteModuleRep.FiberTransport

/-! # Twists and fiber functors on a fixed representation category (EGNO 5.14.4) -/

@[expose] public section
noncomputable section
namespace CatLib.BialgebraTwist

open CategoryTheory Functor.LaxMonoidal FiniteModuleRep
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H]

/-- Use 5.12.8 to transport to the forgetful functor with its ordinary unit,
then recover the twist from its tensor comparison. -/
theorem exists_fiber (P : FiberFunctor k (FiniteModuleRep k H)) :
    ∃ J : BialgebraTwist k H, P ≈ J.fiber := by
  obtain ⟨m, hε, e, he⟩ := exists_forget_monoidal k H P.F P.fiber
  obtain ⟨t, ht, hμ⟩ := exists_twist k H m hε
  let J : BialgebraTwist k H := ⟨t, ht⟩
  let := m
  have hu : ε (forget k H) = ε J.fiber.F := hε
  have hm (X Y : FiniteModuleRep k H) :
      μ (forget k H) X Y = μ J.fiber.F X Y :=
    ModuleCat.hom_ext (LinearMap.ext (hμ X Y))
  exact ⟨J, e, ⟨he.unit.trans hu, fun X Y =>
    (he.tensor X Y).trans (congrArg (fun f => _ ≫ f) (hm X Y))⟩⟩

/-- Going from twists to fiber functors on classes is injective by the gauge formula. -/
def toFiberClasses (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : Classes k H → FiberFunctor.Classes k (FiniteModuleRep k H) :=
  Quotient.map fiber (fun J K => (J.fiber_iso_iff K).mpr)

theorem toFiberClasses_bijective : Function.Bijective (toFiberClasses k H) := by
  constructor
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ J K =>
      intro h
      exact Quotient.sound ((J.fiber_iso_iff K).mp (Quotient.exact h))
  · intro x
    induction x using Quotient.inductionOn with
    | _ P =>
      obtain ⟨J, h⟩ := exists_fiber P
      exact ⟨⟦J⟧, Quotient.sound (Setoid.symm h)⟩

/-- The bijection of Proposition 5.14.4, with no change of the source category. -/
def classification (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : Classes k H ≃ FiberFunctor.Classes k (FiniteModuleRep k H) :=
  Equiv.ofBijective _ toFiberClasses_bijective

@[simp] theorem classification_mk (J : BialgebraTwist k H) :
    classification k H ⟦J⟧ = ⟦J.fiber⟧ := rfl

end CatLib.BialgebraTwist
