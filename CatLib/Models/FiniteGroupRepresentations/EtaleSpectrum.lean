/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:51:57 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.Models.FiniteGroupRepresentations.FunctionInvariants
public import CatLib.FusionCategory.CondensableOrder
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-! # Characters of a connected étale algebra in a representation category

A character of the underlying finite-dimensional commutative algebra
produces an equivariant map to functions on its orbit. Connectedness and
separability make this map a split monomorphism. Independence of distinct
characters gives the opposite dimension bound, proving the map invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k G : Type u) [Field k] [Group G]

namespace FiniteAction

/-- The algebra of functions on a nonempty transitive set is connected étale. -/
theorem etale (X : Type u) [Finite X] [Nonempty X] [MulAction G X]
    [MulAction.IsPretransitive G X] :
    IsConnectedEtaleAlgebraObject k (algebra k G X).X :=
  ⟨⟨commutative k G X, separable k G X⟩,
    (invariantEquiv k G (Classical.arbitrary X)).finrank_eq.trans (Module.finrank_self k)⟩

variable [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]

theorem fpDim (X : Type u) [Finite X] [MulAction G X] :
    fusionFPDim k (algebra k G X).X = Nat.card X := by
  rw [fusionFPDim_eq_finrank]
  exact congrArg (Nat.cast : ℕ → ℝ) (Module.finrank_eq_nat_card_basis (Pi.basisFun k X))

end FiniteAction

/-- The algebra of functions on the homogeneous space of a subgroup. -/
abbrev cosetAlgebra [Finite G] (H : Subgroup G) : Mon (FDRep k G) :=
  FiniteAction.algebra k G (G ⧸ H)

theorem cosetAlgebra_etale [Finite G] (H : Subgroup G) :
    IsConnectedEtaleAlgebraObject k (cosetAlgebra k G H).X :=
  FiniteAction.etale k G (G ⧸ H)

namespace Spectrum
variable {k G} (A : FDRep k G) [MonObj A]

private abbrev carrier :=
  ((Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)).mapMon.obj
    (Mon.mk A)).X

open scoped ModuleCat.MonModuleEquivalenceAlgebra

private def translate (g : G) : carrier A →ₐ[k] carrier A :=
  AlgHom.ofLinearMap (A.ρ g) (by
    have h := congrArg (fun t => t.hom.hom (1 : k)) ((η[A]).comm g)
    exact h.symm) (by
    intro x y
    have h := congrArg (fun t => t.hom.hom (x ⊗ₜ[k] y)) ((μ[A]).comm g)
    exact h.symm)

@[instance_reducible] private def action : MulAction G (carrier A →ₐ[k] k) where
  smul g p := p.comp (translate A g⁻¹)
  one_smul p := by
    ext x
    change p (A.ρ (1 : G)⁻¹ x) = p x
    rw [inv_one, map_one]
    rfl
  mul_smul g h p := by
    ext x
    change p (A.ρ (g * h)⁻¹ x) = p (A.ρ h⁻¹ (A.ρ g⁻¹ x))
    rw [mul_inv_rev, map_mul]
    rfl

private theorem exists_point [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]
    (ha : IsConnectedEtaleAlgebraObject k A) : Nonempty (carrier A →ₐ[k] k) := by
  let := ha.1.1
  let : CommRing (carrier A) := { (inferInstance : Ring (carrier A)) with
    mul_comm := fun x y => by
      have h := congrArg (fun f => f.hom.hom.hom (y ⊗ₜ[k] x)) (IsCommMonObj.mul_comm A)
      exact h }
  let : Module.Finite k (carrier A) := inferInstanceAs (Module.Finite k A)
  have dim := fusionFPDim_pos_of_nonzero k A ha.not_isZero
  rw [fusionFPDim_eq_finrank] at dim
  let : Nontrivial (carrier A) := Module.nontrivial_of_finrank_pos (R := k)
    (M := A) (by exact_mod_cast dim)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (carrier A)
  let := Ideal.Quotient.field m
  exact ⟨(IsAlgClosed.lift (R := k) (M := k)).comp (Ideal.Quotient.mkₐ k m)⟩

attribute [local instance] action

private abbrev characterOrbit (p : carrier A →ₐ[k] k) :=
  MulAction.ofQuotientStabilizer G p

variable [Finite G]

private def evaluation (p : carrier A →ₐ[k] k) :
    A ⟶ (cosetAlgebra k G (MulAction.stabilizer G p)).X where
  hom := InducedCategory.homMk (ModuleCat.ofHom (AlgHom.pi (characterOrbit A p)).toLinearMap)
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    change characterOrbit A p x (A.ρ g a) = characterOrbit A p (g⁻¹ • x) a
    rw [characterOrbit, MulAction.ofQuotientStabilizer_smul]
    change _ = MulAction.ofQuotientStabilizer G p x (A.ρ g⁻¹⁻¹ a)
    rw [inv_inv]

private instance evaluation_isMonHom (p : carrier A →ₐ[k] k) :
    IsMonHom (evaluation A p) where
  one_hom := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    funext x
    exact (characterOrbit A p x).commutes r
  mul_hom := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    funext x
    exact map_mul (characterOrbit A p x) (show carrier A from a) (show carrier A from b)

variable [IsAlgClosed k] [NeZero (Nat.card G : k)]

private theorem evaluation_isIso (p : carrier A →ₐ[k] k)
    (ha : IsConnectedEtaleAlgebraObject k A) : IsIso (evaluation A p) := by
  let : Module.Finite k (carrier A) := inferInstanceAs (Module.Finite k A)
  have hb := cosetAlgebra_etale k G (MulAction.stabilizer G p)
  apply ha.isIso_of_fpDim hb
  refine le_antisymm (ha.fpDim_le hb (evaluation A p)) ?_
  rw [cosetAlgebra, FiniteAction.fpDim, fusionFPDim_eq_finrank, Nat.cast_le]
  exact (Nat.card_le_card_of_injective _ (MulAction.injective_ofQuotientStabilizer G p)).trans
    (card_algHom_le_finrank k (carrier A) k)

/-- Every connected étale algebra in a semisimple ordinary representation category
is the function algebra of a transitive G-set. -/
theorem exists_cosetAlgebra (ha : IsConnectedEtaleAlgebraObject k A) :
    ∃ H : Subgroup G, Nonempty (Mon.mk A ≅ cosetAlgebra k G H) := by
  obtain ⟨p⟩ := exists_point A ha
  have := evaluation_isIso A p ha
  exact ⟨MulAction.stabilizer G p, ⟨Mon.mkIso' (M := A)
    (N := (cosetAlgebra k G (MulAction.stabilizer G p)).X) (asIso (evaluation A p))⟩⟩

end Spectrum
end CatLib.FiniteGroupRepresentations
