/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:19:30 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.EquivalenceCriterion
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Data.Fintype.Shrink

/-!
# Classification independent of the universes of the labels

The graded vector space model uses labels in the universe of the ground field.
Every finite label group has such a copy. The criterion for equivalence reads
directly in the original groups, for any two choices of those copies.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {χ : G → G → kˣ} {ψ : H → H → kˣ} {τ σ : k}

section
variable {A : Type*} [AddCommGroup A]

/-- Pull the bicharacter back along an additive equivalence of label groups. -/
def reindexedPairing (χ : G → G → kˣ) (a : A ≃+ G) (x y : A) : kˣ := χ (a x) (a y)

instance [Fintype G] [Fintype A] [IsParameterPair χ τ] (a : A ≃+ G) :
    IsParameterPair (reindexedPairing χ a) τ where
  map_add_left x y z := by
    rw [reindexedPairing, map_add]
    exact IsSymmetricBicharacter.map_add_left _ _ _
  map_add_right x y z := by
    rw [reindexedPairing, map_add]
    exact IsSymmetricBicharacter.map_add_right _ _ _
  symm x y := IsSymmetricBicharacter.symm (χ := χ) (a x) (a y)
  eq_zero_of_forall_eq_one x h := by
    apply a.injective
    rw [map_zero]
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
    intro y
    obtain ⟨z,rfl⟩ := a.surjective y
    exact h z
  card_mul_sq := by
    rw [Fintype.card_congr a.toEquiv]
    exact IsParameterPair.card_mul_sq (χ := χ)

end

/-- Every finite parameter group admits a copy in the field universe. -/
def resizedParameterIso (χ : G → G → kˣ) (τ : k) [Finite G] :
    ParameterIso (reindexedPairing χ (Shrink.addEquiv : Shrink.{u} G ≃+ G)) τ χ τ :=
  ⟨Shrink.addEquiv, fun _ _ => rfl, rfl⟩

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {α : A → A → kˣ} {β : B → B → kˣ} [IsParameterPair α τ] [IsParameterPair β σ]

/-- A linear tensor equivalence is characterized by an isometry of the
original parameters. The presenting categories may have unrelated universes
of objects and morphisms. -/
theorem equivalent_of_presentations_iff (a : ParameterIso α τ χ τ) (b : ParameterIso β σ ψ σ)
    {C D : Type*} [CategoryTheory.Category C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [CategoryTheory.Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (p : IsTensorEquivalent k C (Category α τ)) (q : IsTensorEquivalent k D (Category β σ)) :
    IsTensorEquivalent k C D ↔ σ = τ ∧ ∃ f : G ≃+ H, ∀ x y, ψ (f x) (f y) = χ x y := by
  constructor
  · intro h
    obtain ⟨e, m, _, l⟩ := (isTensorEquivalent_iff k _ _).mp ((p.symm.trans h).trans q)
    let r := (a.symm.trans (nonempty_parameterIso_of_equivalence e).some).trans b
    exact ⟨r.map_scalar, r.equiv, r.map_pairing⟩
  · rintro ⟨same, f, hf⟩
    let r : ParameterIso χ τ ψ σ := ⟨f,hf,same⟩
    obtain ⟨e, ⟨m⟩, l⟩ := equivalent_of_parameterIso ((a.trans r).trans b.symm)
    exact (p.trans ((isTensorEquivalent_iff k _ _).mpr
      ⟨e,m,Functor.additive_of_preserves_binary_products e.functor,l⟩)).trans q.symm

end CatLib.TambaraYamagami
