/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:47:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialFaces

/-! # Stability of the compatible primitive condition
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
open Axes Growth Growth.Association Growth.Association.Move Growth.Torus groupCohomology
open Sphere Hodge Hodge.Weighted External
variable {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Axes V]
  [FiniteDimensional ℂ V] {R : Ω → Representation ℂ (Ordered r n) V}
  {S : Set (Ordered r n)} [Finite S]
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

open External.Companion External.Companion.Weights
variable (Q : Packets n)

theorem Action.faces (h : Action x R) (z) :
    ∀ᶠ w in around x z, (∃ μ, FaceConditions Q μ (R w)) ↔ ∃ μ, FaceConditions Q μ (R z) := by
  have := ordered_fg r n
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp this)
  have := fin.to_subtype
  obtain ⟨a⟩ := evaluator h gen
  obtain ⟨e⟩ := External.Companion.padic_iso 2
  let φ := atTime e 0
  have v := feasible_stable
    (A := fun w => Table.equations (a.fibre w e) φ)
    (B := fun w => Table.vertices Q (R w))
    (C := fun w => Table.coefficient Q (a.fibre w e) φ)
    (D := fun w => Table.rhs Q (a.fibre w e) φ)
    (table_eqs a φ h) (table_vertices Q h) (table_columns Q a φ h) (table_target Q a φ h) z
  filter_upwards [v] with w t
  exact (Table.feasible Q (a.fibre w e) φ).symm.trans
    (t.trans (Table.feasible Q (a.fibre z e) φ))

theorem Action.edges (h : Action x R) (z) :
    ∀ᶠ w in around x z, EdgeSemisimple (R w) Q ↔ EdgeSemisimple (R z) Q := by
  have e (i : Side) := (h.group (onSide Q r i)).semisimple z
  filter_upwards [eventually_all.mpr e] with w t
  exact ⟨fun l i j k a => (t ⟨(i,j,k),a⟩).mp (l a),
    fun l i j k a => (t ⟨(i,j,k),a⟩).mpr (l a)⟩

omit [Axes V] in
theorem single_iff (hr : 0 < r) (A : Representation ℂ (Ordered r n) V) :
    (∃ μ, Single μ Q A) ↔ EdgeSemisimple A Q ∧ ∃ μ, FaceConditions Q μ A := by
  constructor
  · rintro ⟨μ,k⟩
    exact ⟨k.conditions.1,μ,k.conditions.2⟩
  rintro ⟨s,μ,h⟩
  obtain ⟨e⟩ := External.Companion.padic_iso 2
  obtain ⟨ν,b⟩ := Growth.Coordinates.all_ranks hr e id
  exact ⟨_,Single.correct hr (b.system hr _) s h⟩

theorem Action.chamber (hr : 0 < r) (h : Action x R) (z) :
    ∀ᶠ w in around x z, (∃ μ, Single μ Q (R w)) ↔ ∃ μ, Single μ Q (R z) := by
  filter_upwards [h.edges Q z,h.faces Q z] with w a b
  rw [single_iff Q hr,single_iff Q hr,a,b]

end CatLib.Frobenius.Deformation
