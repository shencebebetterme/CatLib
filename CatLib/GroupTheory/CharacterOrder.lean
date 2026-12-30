/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:38:22 +08:00
-/
module

public import CatLib.GroupTheory.CharacterCount
public import CatLib.GroupTheory.CharacterRestriction
public import CatLib.GroupTheory.CharacterIndex
public import CatLib.GroupTheory.PreMetricOrder
public import Mathlib.GroupTheory.Sylow

/-! # Finite group characters in positive characteristic

A character into the units of a field kills every subgroup of order a
power of the characteristic. For an algebraically closed field this is
the only obstruction on the abelianization. Evaluation identifies the
characters with those of the quotient by the corresponding Sylow subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib
variable (k G : Type*) [Field k] [Group G]

theorem finite_character_group [Finite G] : Finite (G →* kˣ) := by
  let := Fintype.ofFinite G
  let f : (G →* kˣ) → (G →* k) := fun χ => (Units.coeHom k).comp χ
  have inj : Function.Injective f := fun χ ψ h =>
    MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun h x)
  exact ((linearIndependent_monoidHom G k).comp f inj).finite

/-- The order is invertible in the field even if the order of the
original group is not. -/
theorem card_characters_ne_zero [Finite G] : (Nat.card (G →* kˣ) : k) ≠ 0 := by
  let := finite_character_group k G
  exact card_ne_zero_of_separating_characters (fun x : G => MonoidHom.eval x)
    (fun χ h => MonoidHom.ext h)

/-- A field containing all roots of unity of order prime to its
characteristic separates the abelianization whenever the original
group has order invertible in the field. -/
theorem enough_abelian_roots_of_card_ne_zero [IsAlgClosed k] [Finite G]
    (order : (Nat.card G : k) ≠ 0) :
    HasEnoughRootsOfUnity k (Monoid.exponent (Abelianization G)) := by
  have dvd : Nat.card (Abelianization G) ∣ Nat.card G := (commutator G).index_dvd_card
  obtain ⟨n,eq⟩ := (@Group.exponent_dvd_nat_card (Abelianization G) _).trans dvd
  let : NeZero (Monoid.exponent (Abelianization G) : k) :=
    ⟨fun h => order (by rw [eq,Nat.cast_mul,h,zero_mul])⟩
  exact inferInstance

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- No finiteness assumption on the source or subgroup is needed. -/
theorem character_kills_pGroup {G : Type*} [Group G] (χ : G →* kˣ)
    {H : Subgroup G} (h : IsPGroup p H) : H ≤ χ.ker := by
  intro x hx
  obtain ⟨n,e⟩ := h (⟨x,hx⟩ : H)
  change χ x = 1
  apply Units.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := p ^ n)
  rw [sub_pow_char_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
    show x ^ p ^ n = 1 from congrArg H.subtype e, map_one, Units.val_one, one_pow, sub_self]

/-- Descent across a normal subgroup of characteristic-power torsion. -/
def charactersQuotientPGroup {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] (h : IsPGroup p H) : (G →* kˣ) ≃* (G ⧸ H →* kˣ) where
  toFun χ := QuotientGroup.lift H χ (character_kills_pGroup k χ h)
  invFun χ := χ.comp (QuotientGroup.mk' H)
  left_inv _ := rfl
  right_inv _ := QuotientGroup.monoidHom_ext H rfl
  map_mul' _ _ := QuotientGroup.monoidHom_ext H rfl

variable [IsAlgClosed k] {A : Type*} [CommGroup A] [Finite A]

omit [IsAlgClosed k] in
theorem exponent_sylow_quotient_ne_zero (S : Sylow p A) :
    (Monoid.exponent (A ⧸ (S : Subgroup A)) : k) ≠ 0 := by
  intro h
  apply S.not_dvd_index
  rw [Subgroup.index_eq_card]
  exact ((CharP.cast_eq_zero_iff k p _).mp h).trans Group.exponent_dvd_nat_card

theorem card_characters_eq_sylow_index (S : Sylow p A) :
    Nat.card (A →* kˣ) = (S : Subgroup A).index := by
  let : NeZero (Monoid.exponent (A ⧸ (S : Subgroup A)) : k) :=
    ⟨exponent_sylow_quotient_ne_zero k S⟩
  rw [Nat.card_congr (charactersQuotientPGroup k S.isPGroup').toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Subgroup.index_eq_card]

theorem subsingleton_characters_iff_isPGroup (A : Type*) [CommGroup A] [Finite A] :
    Subsingleton (A →* kˣ) ↔ IsPGroup p A := by
  constructor
  · intro h
    let S : Sylow p A := Classical.arbitrary _
    have one : Nat.card (A →* kˣ) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h,⟨1⟩⟩
    rw [card_characters_eq_sylow_index k S,Subgroup.index_eq_one] at one
    exact IsPGroup.of_card (show Nat.card A = p ^ (Nat.card A).factorization p by
      simpa only [one,Subgroup.card_top] using S.card_eq_multiplicity)
  · intro h
    have trivial (χ : A →* kˣ) : χ = 1 := MonoidHom.ext fun x =>
      character_kills_pGroup k χ (h.to_subgroup ⊤) (Subgroup.mem_top x)
    exact ⟨fun χ ψ => (trivial χ).trans (trivial ψ).symm⟩

/-- In positive characteristic, the right kernel detects the entire
Sylow subgroup in the abelianization. -/
theorem character_pairing_right_kernel_charP {G H T : Type*} [Group G] [Group H] [Group T]
    [Finite (Abelianization G)] (e : T ≃* (G →* kˣ)) (f : H →* G)
    (b : T →* H →* kˣ) (ev : ∀ t x, b t x = e t (f x))
    (S : Sylow p (Abelianization G)) :
    b.flip.ker = (S : Subgroup (Abelianization G)).comap (Abelianization.of.comp f) := by
  let P := (S : Subgroup (Abelianization G))
  let q := QuotientGroup.mk' P
  let d := (e.trans (abelianizedCharacters G k)).trans (charactersQuotientPGroup k S.isPGroup')
  let : NeZero (Monoid.exponent (Abelianization G ⧸ P) : k) :=
    ⟨exponent_sylow_quotient_ne_zero k S⟩
  rw [evaluation_right_kernel d (q.comp (Abelianization.of.comp f)) b ev]
  ext x
  exact QuotientGroup.eq_one_iff _

variable [Finite G]

theorem subsingleton_characters_iff_abelianization_isPGroup :
    Subsingleton (G →* kˣ) ↔ IsPGroup p (Abelianization G) := by
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  exact (Abelianization.lift : (G →* kˣ) ≃ (Abelianization G →* kˣ)).subsingleton_congr.trans
    (subsingleton_characters_iff_isPGroup k _)

omit [Fact p.Prime] [CharP k p] in
/-- The prime-to-characteristic part of the order of the abelianization
counts all one-dimensional characters. -/
theorem card_characters_eq_ordCompl (q : ℕ) [CharP k q] :
    Nat.card (G →* kˣ) = ordCompl[q] (Nat.card (Abelianization G)) := by
  rcases CharP.char_is_prime_or_zero k q with h|rfl
  · let : Fact q.Prime := ⟨h⟩
    let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
    let S : Sylow q (Abelianization G) := Classical.arbitrary _
    rw [Nat.card_congr (Abelianization.lift : (G →* kˣ) ≃ (Abelianization G →* kˣ)),
      card_characters_eq_sylow_index k S]
    apply Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos _ q)
    rw [Nat.ordProj_mul_ordCompl_eq_self, ← S.card_eq_multiplicity, Subgroup.card_mul_index]
  · let := CharP.charP_to_charZero k
    rw [card_characters_eq_abelianization, Nat.ordCompl_of_not_prime _ _ (by decide)]

end CatLib
