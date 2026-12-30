/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:28:16 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitEnd
public import CatLib.CategoryTheory.Semisimple.SimpleEmbedding

/-! # Orbit projectors without a splitting field

A module endomorphism of the identity need not be scalar on a simple
object. An idempotent always acts there by zero or one. Propagating that
value along the orbit identifies all idempotents, even for a nonsemisimple
exact module category over a field which does not split its simples.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

namespace ModuleFunctor
local notation "O" => ActionOrbit k h

/-- Idempotents of the identity module functor correspond to the subsets of
its action orbits. On every object in each orbit the value is constant. -/
theorem idempotent_iff_existsUnique_support (a : End (ModuleFunctor.id C M)) :
    a * a = a ↔ ∃! S : Set O, orbitScalars k h (S.indicator 1) = a := by
  have inj : Function.Injective (fun S : Set O => orbitScalars k h (S.indicator 1)) := by
    intro S T hST
    ext o
    have e := congrFun (orbitScalars_injective k h hST) o
    by_cases hs : o ∈ S <;> by_cases ht : o ∈ T <;> simp_all [Set.indicator]
  constructor
  · intro idem
    let S : Set O := {o | ∀ ⦃X : M⦄, actionComponent k h o X → a.asHom.hom.app X = 𝟙 X}
    refine existsUnique_of_exists_of_unique ⟨S, ?_⟩ fun _ _ h₁ h₂ => inj (h₁.trans h₂.symm)
    apply idEnd_ext k h
    intro o X hx
    rw [orbitScalars_app k h _ o hx]
    induction o using Quotient.inductionOn with
    | _ i =>
      have ii : actionComponent k h (Quotient.mk _ i) i.rep := (simpleSupportIn_rep_iff _ _).mpr rfl
      have e : a.asHom.hom.app i.rep ≫ a.asHom.hom.app i.rep = a.asHom.hom.app i.rep :=
        congrArg (fun t : End (ModuleFunctor.id C M) => t.asHom.hom.app i.rep) idem
      rcases idempotent_of_simple i.rep _ e with hz | hu
      · have ho : Quotient.mk _ i ∉ S := fun hs => id_nonzero i.rep ((hs ii).symm.trans hz)
        have h0 := scalar_of_orbit a h (r := (0 : k)) (i := i) (by simpa using hz) hx
        rw [Set.indicator_of_notMem ho, h0]
      · have ho : Quotient.mk _ i ∈ S := by
          intro Y hy
          simpa using scalar_of_orbit a h (r := (1 : k)) (i := i) (by simpa using hu) hy
        rw [Set.indicator_of_mem ho, ho hx]
        simp
  · rintro ⟨S, rfl, _⟩
    rw [← map_mul]
    congr 1
    ext o
    by_cases hs : o ∈ S <;> simp [hs]

end ModuleFunctor

namespace DualModuleCategory
local notation "O" => ActionOrbit k h
local notation "D" => DualModuleCategory C M k

/-- On any base field, the orbit scalars embed into the endomorphisms of the
dual unit. Over an algebraically closed field this is the inverse of
`unitEndEquiv`. -/
def unitOrbitScalars : (O → k) →ₐ[k] End (𝟙_ D) :=
  (unitEndForget k).symm.toAlgHom.comp (ModuleFunctor.orbitScalars k h)

theorem unitOrbitScalars_injective : Function.Injective (unitOrbitScalars k h) :=
  (unitEndForget k).symm.injective.comp (ModuleFunctor.orbitScalars_injective k h)

theorem unitOrbitScalars_app (f : O → k) (o : O) {X : M} (hx : actionComponent k h o X) :
    (unitOrbitScalars k h f).asHom.unmop.hom.hom.app X = f o • 𝟙 X :=
  ModuleFunctor.orbitScalars_app k h f o hx

theorem idempotent_mem_range (a : End (𝟙_ D)) (ha : a * a = a) :
    a ∈ Set.range (unitOrbitScalars k h) := by
  obtain ⟨S, hs, _⟩ := (ModuleFunctor.idempotent_iff_existsUnique_support k h
      (unitEndForget k a)).mp (by rw [← map_mul, ha])
  exact ⟨S.indicator 1, (unitEndForget k).symm_apply_eq.mpr hs⟩

end DualModuleCategory
end CatLib
