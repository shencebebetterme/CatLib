/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:22:04 +08:00
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Restriction of characters and the abelianization

A bicharacter obtained by evaluating all characters of a group along a
homomorphism is faithful on the left exactly for surjections onto the
abelianization. Only that abelianization needs to be finite.
-/

public section
namespace CatLib
variable {G H T M : Type*} [Group G] [Group H] [Group T] [CommMonoid M]
  [Finite (Abelianization G)] [HasEnoughRootsOfUnity M (Monoid.exponent (Abelianization G))]
  (e : T ≃* (G →* Mˣ)) (f : H →* G) (b : T →* H →* Mˣ)
  (ev : ∀ t x, b t x = e t (f x))

include ev

/-- The right kernel is the preimage of the commutator subgroup. -/
theorem character_pairing_right_kernel :
    b.flip.ker = (Abelianization.of.comp f).ker := by
  ext x
  change b.flip x = 1 ↔ Abelianization.of (f x) = 1
  constructor
  · intro h
    by_contra ne
    obtain ⟨χ,n⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Abelianization G) M ne
    obtain ⟨t,ht⟩ := e.surjective (χ.comp Abelianization.of)
    apply n
    change (χ.comp Abelianization.of) (f x) = 1
    rw [← ht,← ev]
    exact DFunLike.congr_fun h t
  · intro h
    apply MonoidHom.ext
    intro t
    change b t x = 1
    rw [ev,← Abelianization.lift_apply_of,h,map_one]

theorem character_pairing_injective_iff :
    Function.Injective b ↔ Function.Surjective (Abelianization.of.comp f) := by
  constructor
  · intro inj y
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff M
      (Abelianization.of.comp f).range y).mp
    intro χ trivial
    obtain ⟨t,ht⟩ := e.surjective (χ.comp Abelianization.of)
    have h : b t = 1 := by
      apply MonoidHom.ext
      intro x
      rw [ev,ht]
      exact trivial _ ⟨x,rfl⟩
    have he : χ.comp Abelianization.of = 1 := by
      rw [← ht,(injective_iff_map_eq_one b).mp inj t h,map_one]
    refine QuotientGroup.induction_on y ?_
    intro g
    exact DFunLike.congr_fun he g
  · intro sur
    apply (injective_iff_map_eq_one b).mpr
    intro t ht
    apply e.injective
    rw [map_one]
    apply MonoidHom.ext
    intro g
    obtain ⟨x,hx⟩ := sur (Abelianization.of g)
    change e t g = 1
    rw [← Abelianization.lift_apply_of,← hx,MonoidHom.comp_apply,Abelianization.lift_apply_of,
      ← ev,ht,MonoidHom.one_apply]

end CatLib
