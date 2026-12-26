/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Duality.Simplicity
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Unit and duality on the simple skeleton

Choose a right dual only to form its isomorphism class. Any exact pairing
computes the same class. Neither splitness nor algebraic closedness is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

universe w v u
variable {C : Type u} [Category.{v} C]

/-- The number of simple isomorphism classes, with `Nat.card`'s convention
for an infinite skeleton. -/
def simpleRank (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : ℕ :=
  Nat.card (SimpleClass C)

namespace SimpleClass
section
variable [HasZeroMorphisms C]

theorem eq_of_iso {a b : SimpleClass C} (e : a.rep ≅ b.rep) : a = b := by
  rw [← of_rep a, ← of_rep b]
  exact of_eq_iff.mpr ⟨e⟩

theorem rep_iso (X : C) [Simple X] : Nonempty ((of X).rep ≅ X) :=
  ⟨repOfIso X⟩

theorem eq_of_nonempty_rep_iso {a b : SimpleClass C} (h : Nonempty (a.rep ≅ b.rep)) :
    a = b := eq_of_iso h.some

theorem of_surjective (a : SimpleClass C) : ∃ (X : C) (_ : Simple X), of X = a :=
  ⟨a.rep, inferInstance, a.of_rep⟩

theorem exists_rep (a : SimpleClass C) :
    ∃ (X : C) (h : Simple X), a = @of _ _ _ X h :=
  ⟨a.rep, inferInstance, a.of_rep.symm⟩

theorem exists_iso_rep (X : C) (_hX : Simple X) :
    ∃ a : SimpleClass C, Nonempty (X ≅ a.rep) :=
  ⟨of X, ⟨(repOfIso X).symm⟩⟩

end
end SimpleClass

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]

theorem SimpleClass.finite_of_admits (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [AdmitsFiniteAbelian k C] : Finite (SimpleClass C) :=
  AdmitsFiniteAbelian.finite_simples (k := k)

/-- The scalar-unit condition alone suffices, even for infinite rank. -/
theorem AdmitsTensor.simple_unit (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [AdmitsTensor k C] : Simple (𝟙_ C) := by
  let := AdmitsMultitensor.rigidCategory k C
  let := AdmitsTensor.withDuals k C
  exact RingCategory.simpleUnit k

/-- Simplicity is preserved by any exact pairing. -/
theorem AdmitsMultitensor.simple_of_exactPairing [AdmitsMultitensor k C]
    (X Y : C) [Simple X] [p : ExactPairing X Y] : Simple Y := by
  let := AdmitsMultitensor.rigidCategory k C
  let := AdmitsMultitensor.withDuals k C
  have := simple_rightDual_of_simple k X
  exact Simple.of_iso (rightDualIso p (RightRigidCategory.rightDual X).exact)

namespace SimpleClass

variable (C) in
/-- The tensor unit as a simple class. -/
def unit [AdmitsTensor k C] : SimpleClass C :=
  @of _ _ _ (𝟙_ C) (AdmitsTensor.simple_unit k C)

/-- Right duality computed with a specified system of right duals.
This choice retains the definitional description of the representative. -/
def dualWith [AdmitsMultitensor k C] [RightRigidCategory C] (a : SimpleClass C) : SimpleClass C :=
  @of _ _ _ (a.repᘁ) (AdmitsMultitensor.simple_of_exactPairing k a.rep (a.repᘁ))

/-- Right duality on the skeleton when only existence of duals is specified. -/
def dual [AdmitsMultitensor k C] (a : SimpleClass C) : SimpleClass C :=
  letI := AdmitsMultitensor.rigidCategory k C
  dualWith k a

theorem exactPairing_dual [AdmitsMultitensor k C] (a : SimpleClass C) :
    Nonempty (ExactPairing a.rep (dual k a).rep) := by
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.simple_of_exactPairing k a.rep (a.repᘁ)
  exact ⟨exactPairingCongrRight (repOfIso (a.repᘁ))⟩

/-- Every choice of right dual of any representative computes the same class. -/
theorem dual_of [AdmitsMultitensor k C] (X Y : C) [Simple X] [Simple Y] [p : ExactPairing X Y] :
    dual k (of X) = of Y := by
  obtain ⟨q⟩ := exactPairing_dual k (of X)
  have q' : ExactPairing (of X).rep Y := exactPairingCongrLeft (repOfIso X)
  rw [← of_rep (dual k (of X))]
  exact of_eq_iff.mpr ⟨rightDualIso q q'⟩

/-- The class of any chosen right dual agrees with the dual on the skeleton. -/
theorem dual_rep [AdmitsMultitensor k C] (a : SimpleClass C) (Y : C)
    [Simple Y] [ExactPairing a.rep Y] : dual k a = of Y := by
  simpa using dual_of k a.rep Y

/-- Any system of duals gives the same involution on simple classes in a fusion category.
The independence of the choice holds for general multitensor categories. -/
theorem dual_eq_dualWith [AdmitsMultitensor k C] [RightRigidCategory C] (a : SimpleClass C) :
    dual k a = dualWith k a := by
  have := AdmitsMultitensor.simple_of_exactPairing k a.rep (a.repᘁ)
  exact dual_rep k a (a.repᘁ)

/-- Identify a dual class using an arbitrary representative of the target. -/
theorem dual_eq_iff [AdmitsMultitensor k C] [RightRigidCategory C] (a b : SimpleClass C) :
    dual k a = b ↔ Nonempty ((a.repᘁ : C) ≅ b.rep) := by
  have := AdmitsMultitensor.simple_of_exactPairing k a.rep (a.repᘁ)
  rw [dual_rep k a (a.repᘁ)]
  conv_lhs => rhs; rw [← of_rep b]
  exact of_eq_iff

end SimpleClass
end CatLib
