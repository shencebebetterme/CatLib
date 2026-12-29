/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:39:39 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleLoop
public import CatLib.FusionCategory.Braid.BracketComparison
public import CatLib.FusionCategory.Braid.EvenPowers
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided classification for a tadpole generator

For a braided categorification the two channels give a Kauffman bracket.
Its squared coefficient is a primitive root of order `2*r+3`. The sign
of the coefficient is immaterial in the comparison since an even power
already covers every simple. This yields a braided equivalence without
assuming the existence of a ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole.Alcove
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid.Kauffman
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {r : ℕ} {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] [BraidedCategory C]
    (A : Alcove k r C) (h : 0 < r)

include h in
theorem bracket_exists :
    ∃ a : k, a ≠ 0 ∧ A.loop = -(a ^ 2) - a⁻¹ ^ 2 ∧
      (β_ A.gen A.gen).hom = a • 𝟙 _ +
        a⁻¹ • (A.pairing.evaluation' ≫ A.pairing.coevaluation') := by
  let := A.pairing
  exact exists_bracket A.loop_eq (id_nonzero _) (A.loop_sq h) (A.square_finrank h)

/-- The coefficient of the identity in the self-crossing. -/
def coefficient : k := (A.bracket_exists h).choose

theorem coefficient_ne_zero : A.coefficient h ≠ 0 :=
  (A.bracket_exists h).choose_spec.1

theorem bracket [p : ExactPairing A.gen A.gen] :
    (β_ A.gen A.gen).hom = A.coefficient h • 𝟙 _ +
      (A.coefficient h)⁻¹ • (ε_ A.gen A.gen ≫ η_ A.gen A.gen) := by
  have e := SelfPairing.cupCap_eq (k := k) A.pairing p
    (fun f => ⟨endScalar k f, (HasScalarEnd.smul_id f).symm⟩)
  exact (A.bracket_exists h).choose_spec.2.2.trans
    (congrArg (fun x => A.coefficient h • 𝟙 _ + (A.coefficient h)⁻¹ • x) e)

/-- The oriented root of unity that detects the braiding. -/
def braidParameter : k := (A.coefficient h) ^ 2

theorem bracket_loop [ExactPairing A.gen A.gen] :
    η_ A.gen A.gen ≫ ε_ A.gen A.gen =
      (-(A.coefficient h ^ 2) - (A.coefficient h)⁻¹ ^ 2) • 𝟙 (𝟙_ C) :=
  A.loop_eq.trans (congrArg (· • 𝟙 (𝟙_ C)) (A.bracket_exists h).choose_spec.2.1)

theorem loop_parameter : A.loop = -A.braidParameter h - (A.braidParameter h)⁻¹ := by
  rw [braidParameter,← inv_pow]
  exact (A.bracket_exists h).choose_spec.2.1

theorem braidParameter_primitive [CharZero k] :
    IsPrimitiveRoot (A.braidParameter h) (2*r+3) :=
  A.primitive (pow_ne_zero 2 (A.coefficient_ne_zero h)) (A.loop_parameter h)

variable {D : Type*} [Category.{0} D] [FusionCategory k D] [BraidedCategory D]
    (B : Alcove k r D) (F : C ⥤ D) [F.Additive] [F.Linear k]

theorem parameter_map [F.Braided] (e : F.obj A.gen ≅ B.gen) :
    A.braidParameter h = B.braidParameter h := by
  let := A.pairing
  let := B.pairing
  have t := (preservesCrossing_iff F e (A.bracket h) (B.bracket h) B.loop_eq
    (B.loop_sq h)).mp (Functor.LaxBraided.braided (F := F) _ _)
  exact congrArg (· ^ 2) t

/-- Even powers remove the sign ambiguity of the bracket coefficient.
This tests the given monoidal structure on every pair of objects. -/
theorem preserves [F.Monoidal] (e : F.obj A.gen ≅ B.gen)
    (p : A.braidParameter h = B.braidParameter h) (Y Z : C) : PreservesCrossing F Y Z := by
  let := A.pairing
  let := B.pairing
  apply PreservesCrossing.of_even_power F r A.graph.covers _ Y Z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with eq | neg
  · have t := preservesCrossing_of_eq F e (A.bracket h) (B.bracket h) eq
    exact t.tensor_left t
  · have t := map_bracket_neg F e (A.bracket h) (B.bracket h) neg
    exact PreservesCrossing.tensor_left_of_neg F t t

/-- A label-preserving linear braided equivalence is constructed entirely
from equality of the oriented parameters. -/
theorem braided_of_parameter [CharZero k] (p : A.braidParameter h = B.braidParameter h) :
    ∃ E : LinearBraidedEquivalence k C D,
      ∀ i, Nonempty (E.equiv.functor.obj (A.label i).rep ≅ (B.label i).rep) := by
  obtain ⟨E,l,⟨m⟩,g⟩ := A.tensor B (by rw [A.loop_parameter h,B.loop_parameter h,p])
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let b : E.functor.Braided :=
    { m with braided := A.preserves h B E.functor (g (Fin.last r)).some p }
  exact ⟨{ equiv := E },g⟩

end CatLib.SlTwo.Tadpole.Alcove
