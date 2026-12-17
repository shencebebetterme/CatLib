/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:12:59 +08:00
-/
module

public import CatLib.AlgebraicGeometry.QuadraticDescent
public import CatLib.FusionCategory.Finiteness.Tensorators

/-!
# Number-field representatives of tensorators

This is the orbit step of EGNO Corollary 9.1.8 for tensor functors.
Fix linear coordinates on the space of two-cochains in which the
associativity equations have algebraic coefficients. The vanishing of
second cohomology gives a change of basis for the given functor making
all comparison coefficients algebraic. The underlying functor and the
coordinates of its source and target are separate descent problems.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory CatLib.Affine TensoratorSpace
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D ι : Type*} [Category* C] [Category* D] [MultifusionCategory k C]
    [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [Fintype ι]

/-- For any strong monoidal structure on a fixed linear functor, one
can make the tensorator coordinates lie in a common number field by a
monoidal natural isomorphism, provided the comparison equations in
these coordinates have algebraic coefficients. -/
theorem exists_numberField_tensorator (m : F.Monoidal)
    (b : Module.Basis ι k (TwoCochain F))
    (h : AlgebraicCoefficients (associativityForm F k) b) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ n : F.Monoidal,
      (∃ e : F ≅ F, Compatible (tensorator F m) (tensorator F n) e) ∧
      ∀ i, b.coord i (tensorator F n) ∈ K := by
  have := finite_end k F
  have := finite_twoCochain k F
  have := UnitsAlgebra.isDomain k (End F)
  have := UnitsAlgebra.finiteType k (End F)
  have := UnitsAlgebra.formallySmooth k (End F)
  let x : TensoratorSpace F := ⟨_, m, rfl⟩
  let L := associativityForm F k
  have hL (y : TensoratorSpace F) : L y.val y.val = 0 := by
    obtain ⟨_, n, rfl⟩ := y
    exact tensorator_quadratic F k n
  have hex (z : TwoCochain F) (hz : L z x.val + L x.val z = 0) :
      ∃ a : End F, (letI := structureOf x; d₁ F k a.asHom) = z := by
    let := structureOf x
    unfold L at hz
    rw [← structureOf_spec x, associativityForm_derivative] at hz
    obtain ⟨a, ha⟩ := twoCocycle_exact k F z hz
    exact ⟨End.of a, ha⟩
  obtain ⟨K, nf, g, hg⟩ := (unitParameters k (End F)).exists_numberField_quadratic
    (UnitsAlgebra.equiv k (End F)).symm.surjective (regular_changeBasis k x)
    L (fun g => hL (changeBasis x g)) (by
      change ∀ z, L z (changeBasis x 1).val + L (changeBasis x 1).val z = 0 → _
      rw [changeBasis_one]
      exact hex) b h
  refine ⟨K, nf, structureOf (changeBasis x g), ?_, ?_⟩
  · rw [structureOf_spec]
    exact ⟨_, compatible_transport x (Aut.unitsEndEquivAut F g).asIso.symm⟩
  · rw [structureOf_spec]
    exact hg

end CatLib.DavydovYetter
