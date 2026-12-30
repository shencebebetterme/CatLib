/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:33:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicMatrices
public import CatLib.FusionCategory.Frobenius.ArithmeticGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite coefficient fields in the split arithmetic group

The two factors have dense finitely generated subgroups. A continuous
matrix representation of each factor has entries in a finite extension.
Their compositum works on the full arithmetic group and on every curve.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Matrix

variable {G P I : Type} [Group G] [Group.FG G] [Group P] [TopologicalSpace P]
  [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem finite_coefficients_dense {s : G →* P} (d : DenseRange s)
    {M : P →* Matrix I I K} (c : Continuous M) :
    ∃ E : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] E ∧ ∀ x i j, M x i j ∈ E := by
  obtain ⟨E,f,e⟩ := finite_coefficients (M.comp s)
  have : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := f
  have closed : IsClosed (E : Set K) := E.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  refine ⟨E,f,fun x i j => ?_⟩
  exact closure_minimal (s := range s) (by rintro _ ⟨y,rfl⟩; exact e y i j)
    (closed.preimage (c.matrix_elem i j)) (d x)

variable {φ : P ≃ₜ* P} (A : ArithmeticAction φ)

theorem ArithmeticAction.finite_coefficients {s : G →* P} (d : DenseRange s)
    {M : A.Total →* Matrix I I K} (c : Continuous M) :
    ∃ E : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] E ∧ ∀ x i j, M x i j ∈ E := by
  obtain ⟨L,_,l⟩ := finite_coefficients_dense d (M := M.comp A.embed) (c.comp A.continuous_embed)
  obtain ⟨R,_,r⟩ := finite_coefficients_dense (incl_dense (Multiplicative ℤ))
    (M := M.comp A.sectionMap) (c.comp A.continuous_section)
  refine ⟨L ⊔ R,IntermediateField.finiteDimensional_sup L R,fun x i j => ?_⟩
  have e : A.embed (A.left x) * A.sectionMap (A.right x) = x :=
    SemidirectProduct.inl_left_mul_inr_right (φ := A.act) x
  rw [← e,map_mul,Matrix.mul_apply]
  apply IntermediateField.sum_mem
  intro k _
  apply IntermediateField.mul_mem
  · exact (show L ≤ L ⊔ R from le_sup_left) (l _ _ _)
  · exact (show R ≤ L ⊔ R from le_sup_right) (r _ _ _)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {κ : ℂ ≃+* PadicAlgCl p}

theorem ArithmeticAction.curve_coefficients {s : G →* P} (d : DenseRange s)
    {ρ : Representation ℂ A.Total V} (c : PlaceContinuous (L := PadicAlgCl p) κ.toRingHom ρ)
    {H : Type} [Group H] (f : H →* A.Total) :
    ∃ E : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] E ∧
      ∀ x i j, (adicMatrices κ (pull ρ f) x).val i j ∈ E := by
  obtain ⟨E,dE,m⟩ := A.finite_coefficients d
    (M := (Units.coeHom _).comp (adicMatrices κ ρ)) (adicMatrices.cont (κ := κ) c)
  exact ⟨E,dE,fun x => m (f x)⟩

end CatLib.Frobenius.External.Companion
