/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:24:35 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Nonabelian
public import CatLib.RepresentationTheory.OrientedBrauer.Schur

/-! # Semisimplicity of Deligne's general linear, orthogonal and symplectic categories

For all three presentations the trace detects maps outside the integers.
For a summand appearing first in a given word length, only shuffles
contribute to its endomorphism algebra. Maschke's theorem on the finite
shuffle group gives inner inverses. Together these prove Schur's lemma
on indecomposables, hence abelianness and semisimplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {t : k} {σ : Option k}
    (s : Standard σ) (ht : ∀ n : ℤ, t ≠ (n:k))
include s ht

theorem generic_schur : SchurOnIndecomposables (Completed t σ) :=
  schur_of_trace (fun f => trace_detects s ht f)

/-- The abelian structure outside the integer parameters. -/
@[instance_reducible] def genericAbelian : Abelian (Completed t σ) :=
  (generic_schur s ht).abelian k

theorem generic_semisimple :
    letI := genericAbelian s ht
    ∀ V : Completed t σ, IsFiniteSemisimple V := by
  let := genericAbelian s ht
  exact (generic_schur s ht).semisimple k

theorem generic_simple {V : Completed t σ} (h : Indecomposable V) :
    letI := genericAbelian s ht
    Simple V := by
  let := genericAbelian s ht
  exact (generic_schur s ht).simple k h

theorem generic_tensor :
    letI := genericAbelian s ht
    IsTensorCategory k (Completed t σ) := by
  let := genericAbelian s ht
  exact { hom_finite := finiteHom
          finite_length := fun V => (generic_semisimple s ht V).hasFiniteLength
          unit_scalars := unit_scalars t s }

omit s in
/-- EGNO 9.12.10(i). -/
theorem gl_generic :
    letI := genericAbelian (σ := none) (.inl rfl) ht
    IsTensorCategory k (DeligneGL t) ∧ ∀ V : DeligneGL t, IsFiniteSemisimple V :=
  ⟨generic_tensor (.inl rfl) ht,generic_semisimple (.inl rfl) ht⟩

omit s in
/-- EGNO 9.12.13(i), symmetric form. -/
theorem orthogonal_generic :
    letI := genericAbelian (σ := some 1) (.inr (.inl rfl)) ht
    IsTensorCategory k (DeligneO t) ∧ ∀ V : DeligneO t, IsFiniteSemisimple V :=
  ⟨generic_tensor (.inr (.inl rfl)) ht,generic_semisimple (.inr (.inl rfl)) ht⟩

omit s in
/-- EGNO 9.12.13(i), alternating form, with circle value t. -/
theorem symplectic_generic :
    letI := genericAbelian (σ := some (-1)) (.inr (.inr rfl)) ht
    IsTensorCategory k (DeligneSp t) ∧ ∀ V : DeligneSp t, IsFiniteSemisimple V :=
  ⟨generic_tensor (.inr (.inr rfl)) ht,generic_semisimple (.inr (.inr rfl)) ht⟩

omit ht in
theorem abelian_iff : Nonempty (Abelian (Completed t σ)) ↔ ∀ n : ℤ, t ≠ (n:k) := by
  refine ⟨?_,fun h => ⟨genericAbelian s h⟩⟩
  rintro a n rfl
  rcases s with rfl | rfl | rfl
  · exact not_abelian_gl_int k n a
  · exact not_abelian_orthogonal_int k n a
  · exact not_abelian_symplectic_int k n a

omit ht in
/-- The trace degenerates exactly at integer values of the closed circle. -/
theorem trace_nondegenerate_iff : NondegenerateTrace t σ ↔ ∀ n : ℤ, t ≠ (n:k) := by
  refine ⟨fun nd => (abelian_iff s).mp ⟨?_⟩,fun h {_ _} f => trace_detects s h f⟩
  exact (schur_of_trace nd).abelian k

end CatLib.OrientedBrauer
