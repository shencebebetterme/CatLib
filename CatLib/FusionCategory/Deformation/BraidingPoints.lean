/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:31:38 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingAlgebra

/-! # Field-valued points of the algebra of braided symbols

Both the inverse matrices and all auxiliary coordinates are accounted
for in the correspondence. The underlying coordinates of each solution
are the images of the polynomial generators.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open MvPolynomial

variable {I U k : Type z} {M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] [Field k]
    (N : Rules I M) (P : Set (MvPolynomial (N.SymbolCoordinate U) k))
    (K : Type z) [Field K] [Algebra k K]

/-- A solution of the joint symbol equations with the additional conditions in `P`. -/
structure SymbolSolution where
  /-- Forward and inverse recouplings. -/
  recoupling : N.Recoupling K
  /-- A compatible family of crossings with both hexagons. -/
  braiding : BraidingSymbols recoupling
  /-- Values of the additional variables. -/
  parameters : U → K
  /-- The prescribed polynomials vanish at these matrices and parameters. -/
  equations : ∀ p ∈ P, aeval (N.symbolPoint recoupling braiding parameters) p = 0

namespace SymbolSolution
variable {N P K}

/-- Coordinates in the ambient affine space. -/
def coordinates (s : N.SymbolSolution P K) : N.SymbolCoordinate U → K :=
  N.symbolPoint s.recoupling s.braiding s.parameters

theorem coordinates_injective :
    Function.Injective (coordinates (N := N) (P := P) (K := K)) := by
  rintro ⟨A,B,x,h⟩ ⟨A',B',x',h'⟩ e
  have ea : A = A' := by
    apply Recoupling.ext
    intro a b c d
    ext i j
    exact congrFun e (N.fCoord a b c d i j)
  cases ea
  have eb : B = B' := by
    apply BraidingSymbols.ext
    funext a b c i j
    exact congrFun e (N.rCoord a b c i j)
  cases eb
  have ex : x = x' := funext fun i => congrFun e (N.extraCoord i)
  cases ex
  rfl

end SymbolSolution

/-- Recover both matrices and the additional variables from every point. -/
def symbolPointEquiv : N.SymbolSolution P K ≃ zeroLocus K (N.symbolIdeal P) :=
  Equiv.ofBijective
    (fun s => ⟨s.coordinates, (N.mem_symbolZeroLocus P s.coordinates).mpr
      ⟨N.symbolResidual_symbolPoint s.recoupling s.braiding s.parameters, s.equations⟩⟩)
    ⟨fun _ _ h => SymbolSolution.coordinates_injective (congrArg Subtype.val h), by
      rintro ⟨v,h⟩
      obtain ⟨hv,hp⟩ := (N.mem_symbolZeroLocus P _).mp h
      obtain ⟨A,B,x,rfl⟩ := (N.symbolResidual_eq_zero_iff v).mp hv
      exact ⟨⟨A,B,x,hp⟩,rfl⟩⟩

/-- The coordinate algebra represents simultaneous symbols over every extension field. -/
def symbolAlgebraEquiv : (N.SymbolAlgebra P →ₐ[k] K) ≃ N.SymbolSolution P K :=
  (Affine.quotientPointEquiv (N.symbolIdeal P) K).trans (N.symbolPointEquiv P K).symm

@[simp] theorem symbolAlgebraEquiv_symm_mk (s : N.SymbolSolution P K)
    (p : MvPolynomial (N.SymbolCoordinate U) k) :
    (N.symbolAlgebraEquiv P K).symm s (Ideal.Quotient.mk (N.symbolIdeal P) p) =
      aeval s.coordinates p := rfl

@[simp] theorem symbolAlgebraEquiv_coordinates (q : N.SymbolAlgebra P →ₐ[k] K)
    (i : N.SymbolCoordinate U) :
    (N.symbolAlgebraEquiv P K q).coordinates i =
      q (Ideal.Quotient.mk (N.symbolIdeal P) (X i)) := by
  conv_rhs => rw [← (N.symbolAlgebraEquiv P K).symm_apply_apply q]
  rw [symbolAlgebraEquiv_symm_mk, aeval_X]

namespace SymbolSolution

variable {N P K} {L E : Type z} [Field L] [Field E] [Algebra k L] [Algebra k E]

/-- Extend the field of a solution by composing the corresponding algebra homomorphism. -/
def map (s : N.SymbolSolution P K) (f : K →ₐ[k] L) : N.SymbolSolution P L :=
  N.symbolAlgebraEquiv P L (f.comp ((N.symbolAlgebraEquiv P K).symm s))

@[simp] theorem coordinates_map (s : N.SymbolSolution P K) (f : K →ₐ[k] L)
    (i : N.SymbolCoordinate U) : (s.map f).coordinates i = f (s.coordinates i) := by
  rw [map, symbolAlgebraEquiv_coordinates, AlgHom.comp_apply, symbolAlgebraEquiv_symm_mk, aeval_X]

@[simp] theorem recoupling_map (s : N.SymbolSolution P K) (f : K →ₐ[k] L) :
    (s.map f).recoupling = s.recoupling.map f.toRingHom := by
  apply Recoupling.ext
  intro a b c d
  ext i j
  exact s.coordinates_map f (N.fCoord a b c d i j)

@[simp] theorem crossing_map (s : N.SymbolSolution P K) (f : K →ₐ[k] L)
    (a b c : I) (i : N.Slot a b c) (j : N.Slot b a c) :
    (s.map f).braiding.R a b c i j = f (s.braiding.R a b c i j) :=
  s.coordinates_map f (N.rCoord a b c i j)

@[simp] theorem inverse_map (s : N.SymbolSolution P K) (f : K →ₐ[k] L)
    (a b c : I) (i : N.Slot a b c) (j : N.Slot b a c) :
    (s.map f).braiding.invR a b c j i = f (s.braiding.invR a b c j i) :=
  s.coordinates_map f (N.invRCoord a b c j i)

@[simp] theorem parameters_map (s : N.SymbolSolution P K) (f : K →ₐ[k] L) (u : U) :
    (s.map f).parameters u = f (s.parameters u) :=
  s.coordinates_map f (N.extraCoord u)

@[simp] theorem map_id (s : N.SymbolSolution P K) : s.map (AlgHom.id k K) = s := by
  apply coordinates_injective
  funext i
  simp

theorem map_comp (s : N.SymbolSolution P K) (f : K →ₐ[k] L) (g : L →ₐ[k] E) :
    s.map (g.comp f) = (s.map f).map g := by
  apply coordinates_injective
  funext i
  simp

end SymbolSolution

/-- The representing equivalence is natural in the target field. -/
theorem symbolAlgebraEquiv_comp {L : Type z} [Field L] [Algebra k L]
    (q : N.SymbolAlgebra P →ₐ[k] K) (f : K →ₐ[k] L) :
    N.symbolAlgebraEquiv P L (f.comp q) = (N.symbolAlgebraEquiv P K q).map f := by
  rw [SymbolSolution.map,Equiv.symm_apply_apply]

end CatLib.FusionMultiplicity.Rules
