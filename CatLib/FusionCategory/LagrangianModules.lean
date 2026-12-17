/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:55:41 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Trivialization

/-! # Vector spaces as local modules of a Lagrangian algebra

For a connected étale algebra in a nondegenerate braided fusion category,
`FPdim(A)² = FPdim(C)` precisely when its local modules are braided equivalent
to vector spaces. The equivalence takes `M` to `Hom_A(A,M)`.
See Davydov–Müger–Nikshych–Ostrik, §4.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
universe v u
variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

namespace LocalModules
/-- For Lagrangian `A`, the functor `M ↦ Hom_{C_A⁰}(A_A,M)` is an equivalence with `Vec_k`. -/
def lagrangianEquivalence (lag : IsLagrangianAlgebra k A) : LocalModules A ≌ FGModuleCat.{v} k := by
  letI := braidedFusion k A h
  letI := (braidedFusion k A h).rigid
  let units := (isLagrangianAlgebra_iff_local_units k A h nd).mp lag
  letI := UnitHom.isEquivalence k (IsTensorCategory.unit_scalars (C := LocalModules A) (k := k)) units
  exact (UnitHom.functor (C := LocalModules A) k).asEquivalence

/-- The equivalence carries the local crossing to the flip of vector spaces.
Its tensorator pairs maps `A → M` and `A → N` by tensoring over `A`. -/
@[instance_reducible] def lagrangianEquivalenceBraided (lag : IsLagrangianAlgebra k A) :
    letI := braidedFusion k A h
    (lagrangianEquivalence k A h nd lag).functor.Braided := by
  letI := braidedFusion k A h
  letI := (braidedFusion k A h).rigid
  exact UnitHom.braided k (IsTensorCategory.unit_scalars (C := LocalModules A) (k := k))
    ((isLagrangianAlgebra_iff_local_units k A h nd).mp lag)
end LocalModules

include nd

/-- A connected étale `A` is Lagrangian iff there exists a linear braided tensor
equivalence `C_A⁰ ≌ Vec_k`, with the usual tensor product on finite-dimensional spaces. -/
theorem isLagrangianAlgebra_iff_local_vec :
    letI := LocalModules.braidedFusion k A h
    IsLagrangianAlgebra k A ↔ ∃ e : LocalModules A ≌ FGModuleCat.{v} k,
      e.functor.Linear k ∧ Nonempty e.functor.Braided := by
  let := LocalModules.braidedFusion k A h
  constructor
  · intro lag
    exact ⟨LocalModules.lagrangianEquivalence k A h nd lag,
      inferInstanceAs ((UnitHom.functor (C := LocalModules A) k).Linear k),
      ⟨LocalModules.lagrangianEquivalenceBraided k A h nd lag⟩⟩
  · rintro ⟨e, _, ⟨br⟩⟩
    let := br
    let : e.functor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (inferInstanceAs (PreservesFiniteColimits e.functor))
    apply (isLagrangianAlgebra_iff_local_units k A h nd).mpr
    intro M
    apply (isSumOfTensorUnits_map_iff e.functor e.fullyFaithfulFunctor M).mp
    obtain ⟨n,V,s,⟨iso⟩⟩ := FiniteVectorSpaces.semisimple k (e.functor.obj M)
    let (i : Fin n) : Simple (V i) := s i
    exact ⟨n, ⟨iso ≪≫ biproduct.mapIso (fun i => (FiniteVectorSpaces.line_iso_simple k (V i)).some.symm)⟩⟩

end CatLib
