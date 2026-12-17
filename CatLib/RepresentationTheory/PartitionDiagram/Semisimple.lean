/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:19:54 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Triangles
public import CatLib.RepresentationTheory.PartitionDiagram.Schur
public import CatLib.RepresentationTheory.PartitionDiagram.Nonabelian
public import CatLib.CategoryTheory.Linear.SemisimpleCriterion
public import CatLib.CategoryTheory.Monoidal.KaroubiRigidity
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Semisimplicity of Deligne's symmetric group category

Rows are self-dual for all parameters. Outside the nonnegative integers,
the trace pairing and the permutation part give Schur's lemma on
indecomposable objects, hence a semisimple abelian tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {t : k}

/-- Cup and cap for a self-dual row. -/
@[instance_reducible] def rowPairing (X : Row t) : ExactPairing X X where
  coevaluation' := diagram (X := empty t) (Y := join X X) (cup X)
  evaluation' := diagram (X := join X X) (Y := empty t) (cap X)
  coevaluation_evaluation' := snake_right X
  evaluation_coevaluation' := snake_left X

instance : RigidCategory (Row t) where
  rightDual X := by exact { rightDual := X, exact := rowPairing X }
  leftDual X := by exact { leftDual := X, exact := rowPairing X }

theorem empty_scalars (t : k) : Function.Bijective (algebraMap k (End (empty t))) := by
  let P := graph (Equiv.refl (empty t))
  have one (c : k) : (algebraMap k (End (empty t)) c).asHom = Finsupp.single P c := by
    change c • Finsupp.single P (1:k) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · intro a b h
    have d := congrArg End.asHom h
    rw [one, one] at d
    exact Finsupp.single_injective P d
  · intro f
    refine ⟨coeff P f.asHom, End.ext ?_⟩
    rw [one]
    apply Finsupp.ext
    intro Q
    have e : P = Q := by
      apply Setoid.ext
      rintro (a|a) <;> exact Empty.elim a
    subst Q
    exact Finsupp.single_eq_same

theorem unit_scalars (t : k) :
    Function.Bijective (algebraMap k (End (𝟙_ (DeligneRep t)))) :=
  (bijective_algebraMap_end_map_iff k (rows t) (.ofFullyFaithful _) (empty t)).mpr
    (empty_scalars t)

variable [CharZero k] (ht : ∀ n : ℕ, t ≠ (n:k))
include ht

theorem schur : SchurOnIndecomposables (DeligneRep t) :=
  fun _ _ i j f ne => iso_of_nonzero ht i j f ne

/-- EGNO 9.12.5(ii), the abelian structure at a generic parameter. -/
@[instance_reducible] def genericAbelian : Abelian (DeligneRep t) :=
  (schur ht).abelian k

theorem simple_of_indecomposable {X : DeligneRep t} (i : Indecomposable X) :
    letI := genericAbelian ht
    Simple X := by
  let := genericAbelian ht
  exact (schur ht).simple k i

theorem generic_semisimple :
    letI := genericAbelian ht
    ∀ X : DeligneRep t, IsFiniteSemisimple X := by
  let := genericAbelian ht
  exact (schur ht).semisimple k

/-- EGNO 9.12.5(ii). The symmetric monoidal structure on the additive
Karoubi envelope is rigid, locally finite and has scalar unit. -/
theorem generic_tensor :
    letI := genericAbelian ht
    IsTensorCategory k (DeligneRep t) := by
  let := genericAbelian ht
  exact { hom_finite := finiteHom
          finite_length := fun X => (generic_semisimple ht X).hasFiniteLength
          unit_scalars := unit_scalars t }

omit ht in
/-- EGNO 9.12.5(ii–iii). The abelian parameters are exactly those
outside the nonnegative integers. -/
theorem abelian_iff (t : k) :
    Nonempty (Abelian (DeligneRep t)) ↔ ∀ n : ℕ, t ≠ (n:k) := by
  constructor
  · rintro h n rfl
    exact not_abelian k n h
  · exact fun h => ⟨genericAbelian h⟩

end CatLib.PartitionDiagram
