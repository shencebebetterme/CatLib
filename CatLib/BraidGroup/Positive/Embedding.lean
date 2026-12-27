/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/PositiveEmbedding, Garside/Embedding/Proofs.
-/
module

public import CatLib.BraidGroup.Positive
public import CatLib.BraidGroup.Words
public import CatLib.BraidGroup.Positive.Cancellation

@[expose] public section

/-!
# Garside's embedding theorem for the positive braid monoid

The positive braid monoid `B_n⁺`, presented by Artin's relations, is left and right
cancellative, and every monoid homomorphism `B_n⁺ → B_n` that sends generators to generators is
injective. Consequently two positive words represent the same braid exactly when they represent
the same element of `B_n⁺`.

The proofs combine Garside's cancellation argument for complemented presentations
(`CatLib.GroupTheory.ComplementedMonoid`, `CatLib.BraidGroup.Positive.Cube`), the half twist
(`CatLib.BraidGroup.HalfTwist`) and Ore's theorem (`CatLib.GroupTheory.OreEmbedding`).
-/

namespace CatLib.ArtinBraid

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- The relations of the positive braid monoid are Artin's braid relations on `n - 1` letters,
in the form used by the lemma library on complemented presentations. -/
theorem isArtinRel (n : ℕ) : Garside.IsArtinRel (n - 1) (artinMonoidRel n) := by
  intro x y
  unfold artinMonoidRel
  constructor
  · rintro (⟨i, j, h, hx, hy⟩ | ⟨i, j, h, hx, hy⟩)
    · exact Or.inl ⟨i, j, h, hx, hy⟩
    · exact Or.inr ⟨i, j, h, hx, hy⟩
  · rintro (⟨i, j, h, hx, hy⟩ | ⟨i, j, h, hx, hy⟩)
    · exact Or.inl ⟨i, j, h, hx, hy⟩
    · exact Or.inr ⟨i, j, h, hx, hy⟩

/-- The positive braid monoid is left cancellative. -/
theorem left_cancel (a b c : PositiveBraidMonoid n) (h : a * b = a * c) : b = c :=
  (isArtinRel n).mul_left_cancel a b c h

/-- The positive braid monoid is right cancellative. -/
theorem right_cancel (a b c : PositiveBraidMonoid n) (h : a * c = b * c) : a = b :=
  (isArtinRel n).mul_right_cancel a b c h

/-- Any two elements of the positive braid monoid have a common right multiple. -/
theorem exists_common_right_mul (x y : PositiveBraidMonoid n) : ∃ c d, x * c = y * d :=
  (isArtinRel n).exists_common_right_mul x y

/-- Any two elements of the positive braid monoid have a common left multiple. -/
theorem exists_common_left_mul (x y : PositiveBraidMonoid n) : ∃ c d, c * x = d * y :=
  (isArtinRel n).exists_common_left_mul x y

/-- The braid group has the universal property of the group completion of the positive braid
monoid: every homomorphism from the positive braid monoid to a group factors through any
homomorphism to the braid group that sends generators to generators. -/
theorem exists_hom_comp_eq (φ : PositiveBraidMonoid n →* GroupOn n)
    (hφ : ∀ i : Fin (n - 1), φ (σ i) = GroupOn.σ i) {H : Type*} [Group H]
    (ι : PositiveBraidMonoid n →* H) : ∃ ψ : GroupOn n →* H, ∀ x, ψ (φ x) = ι x := by
  have hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      ι (σ i) * ι (σ j) = ι (σ j) * ι (σ i) := by
    intro i j hij
    rw [← map_mul, ← map_mul, σ_comm hij]
  have hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      ι (σ i) * ι (σ j) * ι (σ i) = ι (σ j) * ι (σ i) * ι (σ j) := by
    intro i j hij
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, σ_braid hij]
  refine ⟨GroupOn.lift (fun i => ι (σ i)) hcomm hbraid, fun x => ?_⟩
  have key : (GroupOn.lift (fun i => ι (σ i)) hcomm hbraid).comp φ = ι :=
    hom_ext fun i => by simp [hφ]
  exact DFunLike.congr_fun key x

/-- **Garside's embedding theorem.** A monoid homomorphism from the positive braid monoid to
the braid group that sends every generator `σ i` to the Artin generator `σ i` is injective. -/
theorem injective_of_map_σ (φ : PositiveBraidMonoid n →* GroupOn n)
    (hφ : ∀ i : Fin (n - 1), φ (σ i) = GroupOn.σ i) : Function.Injective φ :=
  (isArtinRel n).injective_of_universal (G := GroupOn n) φ
    fun _ _ ι => exists_hom_comp_eq φ hφ ι

/-- The canonical map from the positive braid monoid is faithful. -/
theorem toBraidGroup_injective (n : ℕ) : Function.Injective (toBraidGroup n) :=
  injective_of_map_σ _ toBraidGroup_σ

/-- The value of a positive word on the generators of the positive braid monoid is the element
that the word represents. -/
theorem lift_σ_eq_mk (u : FreeMonoid (Fin (n - 1))) :
    FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) u = mk n u := by
  have h : FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) = mk n :=
    FreeMonoid.hom_eq fun i => FreeMonoid.lift_eval_of _ _
  rw [h]

/-- Two positive words represent the same braid exactly when they represent the same element
of the positive braid monoid. -/
theorem lift_σ_eq_lift_σ_iff (u v : FreeMonoid (Fin (n - 1))) :
    FreeMonoid.lift (GroupOn.σ : Fin (n - 1) → GroupOn n) u =
        FreeMonoid.lift GroupOn.σ v ↔
      FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) u = FreeMonoid.lift σ v := by
  have eq : (toBraidGroup n).comp (mk n) =
      FreeMonoid.lift (GroupOn.σ : Fin (n - 1) → GroupOn n) :=
    FreeMonoid.hom_eq fun i => by simp
  rw [← eq, MonoidHom.comp_apply, MonoidHom.comp_apply, (toBraidGroup_injective n).eq_iff,
    lift_σ_eq_mk, lift_σ_eq_mk]

end PositiveBraidMonoid

end CatLib.ArtinBraid

/-!
# Proof of Garside's embedding theorem

The positive braid monoid is presented by Artin's relations, a complemented presentation that
satisfies the cube condition; it is therefore cancellative and has common multiples, and Ore's
theorem embeds it in its group of fractions, which is the braid group by the universal property
of the two presentations.
-/

namespace CatLib.ArtinBraid

/-- Positive words have the same value in the group precisely when they are
equal by the positive Artin relations. Cancellation holds on both sides. -/
theorem positiveBraidMonoid_embedding (n : ℕ) :
    (∃ φ : PositiveBraidMonoid n →* GroupOn n,
        (∀ i : Fin (n - 1), φ (PositiveBraidMonoid.σ i) = GroupOn.σ i) ∧
          Function.Injective φ) ∧
      (∀ u v : FreeMonoid (Fin (n - 1)),
        FreeMonoid.lift (GroupOn.σ : Fin (n - 1) → GroupOn n) u =
            FreeMonoid.lift (GroupOn.σ : Fin (n - 1) → GroupOn n) v ↔
          PositiveBraidMonoid.mk n u = PositiveBraidMonoid.mk n v) ∧
      (∀ a b c : PositiveBraidMonoid n, a * b = a * c → b = c) ∧
      ∀ a b c : PositiveBraidMonoid n, b * a = c * a → b = c := by
  refine ⟨⟨PositiveBraidMonoid.toBraidGroup n, PositiveBraidMonoid.toBraidGroup_σ, PositiveBraidMonoid.toBraidGroup_injective n⟩, fun u v => ?_,
    fun a b c h => PositiveBraidMonoid.left_cancel a b c h,
    fun a b c h => PositiveBraidMonoid.right_cancel b c a h⟩
  rw [PositiveBraidMonoid.lift_σ_eq_lift_σ_iff, PositiveBraidMonoid.lift_σ_eq_mk,
    PositiveBraidMonoid.lift_σ_eq_mk]

end CatLib.ArtinBraid
