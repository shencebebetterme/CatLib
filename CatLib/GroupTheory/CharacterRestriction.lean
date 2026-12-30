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

@[expose] public section
noncomputable section
namespace CatLib
section Abelian

variable {A H T M : Type*} [CommGroup A] [Group H] [Group T] [CommMonoid M]
  (e : T ≃* (A →* Mˣ)) (f : H →* A) (b : T →* H →* Mˣ)
  (ev : ∀ t x, b t x = e t (f x))

include ev

/-- Characters vanishing on the image of a homomorphism are exactly
the characters of its cokernel. No finiteness is required. -/
def evaluationKernelEquiv : b.ker ≃* (A ⧸ f.range →* Mˣ) := by
  have vanish (t : b.ker) : f.range ≤ (e t.val).ker := by
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker, ← ev, show b t.val = 1 from t.property, MonoidHom.one_apply]
  let d : b.ker →* (A ⧸ f.range →* Mˣ) := MonoidHom.mk'
    (fun t => QuotientGroup.lift _ _ (vanish t)) (fun t u => by
      apply QuotientGroup.monoidHom_ext
      change e (t.val * u.val) = e t.val * e u.val
      rw [map_mul])
  refine MulEquiv.ofBijective d ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (e.injective (congrArg
      (fun χ : A ⧸ f.range →* Mˣ => χ.comp (QuotientGroup.mk' _)) h))
  intro χ
  obtain ⟨t,ht⟩ := e.surjective (χ.comp (QuotientGroup.mk' f.range))
  have z : t ∈ b.ker := by
    apply MonoidHom.ext
    intro x
    rw [ev, ht, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr (show f x ∈ f.range from ⟨x,rfl⟩), map_one]
    rfl
  exact ⟨⟨t,z⟩,QuotientGroup.monoidHom_ext _ ht⟩

variable [Finite A] [HasEnoughRootsOfUnity M (Monoid.exponent A)]

/-- Separation by characters of the target detects the right kernel. -/
theorem evaluation_right_kernel : b.flip.ker = f.ker := by
  ext x
  change b.flip x = 1 ↔ f x = 1
  constructor
  · intro h
    by_contra ne
    obtain ⟨χ,n⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A M ne
    obtain ⟨t,rfl⟩ := e.surjective χ
    exact n ((ev t x).symm.trans (DFunLike.congr_fun h t))
  intro h
  apply MonoidHom.ext
  intro t
  change b t x = 1
  rw [ev,h,map_one]

end Abelian

/-- Multiplicative form of the universal property for characters. -/
def abelianizedCharacters (G M : Type*) [Group G] [CommMonoid M] :
    (G →* Mˣ) ≃* (Abelianization G →* Mˣ) where
  toEquiv := Abelianization.lift
  map_mul' _ _ := Abelianization.hom_ext _ _ rfl

variable {G H T M : Type*} [Group G] [Group H] [Group T] [CommMonoid M]
  (e : T ≃* (G →* Mˣ)) (f : H →* G) (b : T →* H →* Mˣ)
  (ev : ∀ t x, b t x = e t (f x))

include ev

def characterPairingKernel :
    b.ker ≃* (Abelianization G ⧸ (Abelianization.of.comp f).range →* Mˣ) :=
  evaluationKernelEquiv (e.trans (abelianizedCharacters G M)) (Abelianization.of.comp f) b ev

theorem character_pairing_injective_iff_trivial :
    Function.Injective b ↔ Subsingleton
      (Abelianization G ⧸ (Abelianization.of.comp f).range →* Mˣ) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one, Nat.card_eq_one_iff_unique,
    and_iff_left (show Nonempty b.ker from ⟨1⟩)]
  exact (characterPairingKernel e f b ev).toEquiv.subsingleton_congr

variable [Finite (Abelianization G)]
  [HasEnoughRootsOfUnity M (Monoid.exponent (Abelianization G))]

/-- The right kernel is the preimage of the commutator subgroup. -/
theorem character_pairing_right_kernel :
    b.flip.ker = (Abelianization.of.comp f).ker :=
  evaluation_right_kernel (e.trans (abelianizedCharacters G M)) (Abelianization.of.comp f) b ev

theorem character_pairing_injective_iff :
    Function.Injective b ↔ Function.Surjective (Abelianization.of.comp f) := by
  rw [character_pairing_injective_iff_trivial e f b ev]
  let R := (Abelianization.of.comp f).range
  constructor
  · intro h y
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff M R y).mp
    intro χ trivial
    have one := h.elim (QuotientGroup.lift R χ trivial) 1
    exact DFunLike.congr_fun one (QuotientGroup.mk' R y)
  intro sur
  have z (χ : Abelianization G ⧸ R →* Mˣ) : χ = 1 := by
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro y
    have t : y ∈ R := sur y
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr t, map_one]
    rfl
  exact ⟨fun χ ψ => (z χ).trans (z ψ).symm⟩

end CatLib
