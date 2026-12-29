/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:09:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Operations
public import CatLib.TensorCategory.Module.InducedUnitTransport
import CatLib.TensorCategory.Module.ActionConjugation

/-! # The full center of a module category

The central action sends an object of the Drinfeld center to a module
endofunctor. Its maps to the identity are represented by the action end.
The evaluation of this representing object respects the multiplication
and unit of the action end algebra. Conjugating the action transports the
representing algebra along any module equivalence.
-/

public section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonObj Category TensorFunctor DualModuleCategory
attribute [local instance] actionLeft_preservesFiniteColimits additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k ⋙ Center.forget (D)
local notation "a" => liftAdj k C M

/-- A full center represents module natural transformations from the central
action to the identity. Multiplication acts by successive evaluation. -/
def IsFullCenter (L : Mon (Center C)) : Prop :=
  ∃ p : (J).obj L.X ⟶ 𝟙_ (D),
    (∀ Z : Center C, Function.Bijective (fun f : Z ⟶ L.X => (J).map f ≫ p)) ∧
    Functor.LaxMonoidal.μ (J) L.X L.X ≫ (J).map μ[L.X] ≫ p =
      (p ⊗ₘ p) ≫ (λ_ (𝟙_ (D))).hom ∧
    Functor.LaxMonoidal.ε (J) ≫ (J).map η[L.X] ≫ p = 𝟙 _

/-- The action end is the canonical full center, including its algebra structure. -/
theorem isFullCenter_algebra : IsFullCenter k C M (algebra k C M).toMon :=
  ⟨(a).counit.app (𝟙_ (D)), fun Z => ((a).homEquiv Z (𝟙_ (D))).symm.bijective,
    inducedUnit_mul_counit (a), induced_unit (a)⟩

/-- A representing algebra is determined up to isomorphism in the center. -/
theorem isFullCenter_iff (L : Mon (Center C)) :
    IsFullCenter k C M L ↔ Nonempty (L ≅ (algebra k C M).toMon) := by
  constructor
  · rintro ⟨p, h, m, _⟩
    exact induced_of_universal (a) L p h m
  rintro ⟨i⟩
  obtain ⟨p, h, m, u⟩ := isFullCenter_algebra k C M
  refine ⟨(J).map i.hom.hom ≫ p, fun Z => ?_, ?_, ?_⟩
  · let e := (Mon.forget (Center C)).mapIso i
    have r := (h Z).comp ((Iso.refl Z).homCongr e).bijective
    simp only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, id_comp,
      Functor.map_comp, assoc] at r
    exact r
  · rw [← (J).map_comp_assoc, IsMonHom.mul_hom, (J).map_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, m, tensorHom_comp_tensorHom_assoc]
  · rw [← (J).map_comp_assoc, IsMonHom.one_hom, u]

variable (N : Type*) [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

/-- Module equivalences preserve the full center as an algebra in the Drinfeld center. -/
theorem algebra_iso_of_equivalence (T : ModuleEquivalence C M N) :
    Nonempty ((algebra k C M).toMon ≅ (algebra k C N).toMon) := by
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  exact induced_of_square (liftAdj k C N) (a) (T.dualEquivalence k).functor
    (ModuleFunctor.conjugate_action T k)

end CatLib.ActionEnd
