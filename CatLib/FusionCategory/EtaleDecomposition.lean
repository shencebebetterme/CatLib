/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:25:28 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.TensorCategory.Condensation.EtaleSummand
public import CatLib.TensorCategory.Condensation.FiniteModules
public import CatLib.TensorCategory.ExactSequence.Trivial
public import CatLib.TensorCategory.HomFinrank
public import CatLib.TensorCategory.Module.RegularModuleHom

/-! # Connected components of an étale algebra

Simple summands of the regular module have multiplicity one by
commutativity of endomorphisms of the tensor unit. They give the
connected factors of the algebra, without a nondegeneracy assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits

set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Each simple summand of the regular module of a commutative algebra
contains the tensor unit of the ambient category with multiplicity one. -/
theorem RightModules.connected_of_simple_retract [IsCommMonObj A] {M : RightModules A}
    [Simple M] (r : Retract M (regular A)) : Module.finrank k (𝟙_ C ⟶ M.A) = 1 := by
  rw [← (regularHomLinearEquiv k A M).finrank_eq]
  have nz : r.r ≠ 0 := fun z => id_nonzero M (by rw [← r.retract, z, comp_zero])
  apply (finrank_eq_one_iff_of_nonzero' _ nz).mpr
  intro g
  obtain ⟨c, e⟩ := endomorphism_simple_eq_smul_id k (r.i ≫ g)
  have comm : (r.r ≫ r.i) ≫ (g ≫ r.i) = (g ≫ r.i) ≫ (r.r ≫ r.i) :=
    FusionCategory.HomFinrank.unit_end_comm (D := RightModules A) _ _
  have fixed := congrArg (· ≫ r.r) comm
  simp only [Category.assoc, r.retract, Category.comp_id] at fixed
  exact ⟨c, by rw [← fixed, ← e, Linear.comp_smul, Category.comp_id]⟩

/-- An étale algebra is a finite product of connected étale algebras,
with algebra maps as projections. This includes the empty product. -/
theorem IsEtaleAlgebraObject.exists_connected_decomposition (a : IsEtaleAlgebraObject A) :
    ∃ (n : ℕ) (V : Fin n → C) (_ : ∀ j, MonObj (V j)) (e : A ≅ ⨁ V),
      ∀ j, IsConnectedEtaleAlgebraObject k (V j) ∧ IsMonHom (e.hom ≫ biproduct.π V j) := by
  let := a.1
  obtain ⟨n, v, ⟨e⟩⟩ :=
    (RightModules.semisimple_of_fusion k a.2 (RightModules.regular A)).exists_rep_decomposition
  let L (j : Fin n) := (v j).rep
  let R (j : Fin n) : Retract (L j) (RightModules.regular A) :=
    ⟨biproduct.ι L j ≫ e.inv, e.hom ≫ biproduct.π L j, by simp⟩
  choose m eq using fun j => RightModules.etale_of_regular_retract a (R j)
  let U := (rightModuleMonad A).forget
  let u := U.mapIso e ≪≫ U.mapBiproduct L
  refine ⟨n, U.obj ∘ L, m, u, fun j => ⟨⟨(eq j).1, ?_⟩, ?_⟩⟩
  · exact RightModules.connected_of_simple_retract k (R j)
  · have hj : u.hom ≫ biproduct.π (U.obj ∘ L) j = U.map (R j).r := by
      change (U.map e.hom ≫ U.biproductComparison L) ≫ _ = U.map (e.hom ≫ _)
      rw [Category.assoc, U.biproductComparison_π, U.map_comp]
    rw [hj]
    exact (eq j).2

variable {k}

/-- Over an algebraically closed field, any étale algebra in a completely
anisotropic category is a sum of copies of the tensor unit. -/
theorem IsCompletelyAnisotropic.isSumOfTensorUnits (h : IsCompletelyAnisotropic k C)
    (a : IsEtaleAlgebraObject A) : IsSumOfTensorUnits A := by
  obtain ⟨n, V, m, e, he⟩ := a.exists_connected_decomposition k
  exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun j => (Mon.forget C).mapIso
    (h (V j) (he j).1).some.symm)⟩⟩

end CatLib
