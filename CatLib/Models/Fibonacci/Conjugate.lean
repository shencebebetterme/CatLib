/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:29:16 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.ScalarExtension
public import CatLib.Models.Fibonacci

/-! # Conjugate Fibonacci categories

Apply an arbitrary complex field endomorphism to the Fibonacci recoupling,
crossing and twist coefficients. The tensor product, its simple summands
and all fusion rules stay unchanged. The trace and modularity results
hold for any choice of duality.

The Yang–Lee application follows quantum-topology 4934c65, R1240,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.Fibonacci.Conjugate
open Label

variable (σ : ℂ →+* ℂ)

/-- The original labels with the associator obtained by applying `σ` to each F-entry. -/
abbrev Category := (recoupling.map σ).Space

/-- The braiding exchanges homogeneous lines with conjugate R-symbols. -/
instance braided : BraidedCategory (Category σ) :=
  (recoupling.map σ).braided channels_symmetric (fun a b c => σ (R a b c))
    (fun a b c h => (map_ne_zero_iff σ σ.injective).mpr (R_ne_zero a b c h))
    (fun a b c d i j => by
      simpa only [map_sum, map_mul] using! congrArg σ (hexagon_forward a b c d i j))
    (fun a b c d i j => by
      simpa only [map_sum, map_mul] using! congrArg σ (hexagon_reverse a b c d i j))

/-- A choice of duals on the conjugate category. -/
@[instance_reducible] def rigid : RigidCategory (Category σ) :=
  (recoupling.map σ).rigid (by intro a; cases a <;> rfl)
    (fun a => (map_ne_zero_iff σ σ.injective).mpr (F_vacuum_ne_zero a))

/-- The conjugate category has the same two simple classes as Fibonacci. -/
abbrev labels : Label ≃ SimpleClass (Category σ) := GradedVec.simpleClassEquiv ℂ

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The decomposition is independent of the change of associator. -/
def tauTensorTau :
    let X : Category σ := GradedVec.line ℂ tau
    X ⊗ X ≅ (𝟙_ (Category σ)) ⊞ X := Fibonacci.tauTensorTau


theorem balance (a b c : Label) (h : channels.allows a b c) :
    ((Units.map σ.toMonoidHom (twist c)) : ℂ) =
      (Units.map σ.toMonoidHom (twist a) : ℂ) * (Units.map σ.toMonoidHom (twist b) : ℂ) *
        σ (R a b c) * σ (R b a c) := by
  simpa only [map_mul] using! congrArg σ (balancing a b c h)

variable [RigidCategory (Category σ)]

/-- Conjugating all entries of the twist gives a ribbon structure. -/
def ribbon : RibbonStructure (Category σ) :=
  (recoupling.map σ).ribbon (fun a b c => σ (R a b c))
    (fun a => Units.map σ.toMonoidHom (twist a)) (fun _ _ => rfl) channels_symmetric
    (balance σ) (fun a b h => congrArg _ (twist_dual a b h))

/-- Scalar extension commutes with closing a simple ribbon. -/
theorem trace_line (a : Label) :
    ((ribbon σ).trace (𝟙 (show Category σ from GradedVec.line ℂ a))).asHom =
      σ (dimension a) • 𝟙 (𝟙_ (Category σ)) := by
  refine (recoupling.map σ).ribbon_trace_line_of_vacuum (fun a b c => σ (R a b c))
    (fun a => Units.map σ.toMonoidHom (twist a)) (fun _ _ => rfl) channels_symmetric
    (balance σ) (fun a b h => congrArg _ (twist_dual a b h)) a
    (by cases a <;> rfl) (σ (dimension a)) ?_ ?_
  · simpa only [map_mul, map_one] using! congrArg σ (dimension_mul_F a)
  · simpa only [map_mul, map_one] using! congrArg σ (twist_mul_R a)

/-- The unnormalized categorical S-matrix is conjugated entrywise. -/
theorem sMatrix_eq :
    ((ribbon σ).sMatrix ℂ).submatrix (labels σ) (labels σ) = S.map σ := by
  refine (recoupling.map σ).sMatrix_eq_of_line_traces (ribbon σ)
    (fun a b c => σ (R a b c)) channels_symmetric (fun _ _ => rfl)
    (fun a b c h => by rw [R_eq_zero_of_forbidden a b c h, map_zero])
    (fun a => σ (dimension a)) (trace_line σ) _ ?_
  intro a b
  simpa only [map_sum, map_mul] using! congrArg σ (S_eq_braiding_sum a b)

/-- The conjugate category is modular even when the endomorphism is not onto. -/
theorem modular : (ribbon σ).IsModular ℂ := by
  rw [(ribbon σ).isModular_iff_det_submatrix_ne_zero ℂ (labels σ), sMatrix_eq]
  change (σ.mapMatrix S).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff σ σ.injective).mpr S_det_ne_zero

end CatLib.Fibonacci.Conjugate
