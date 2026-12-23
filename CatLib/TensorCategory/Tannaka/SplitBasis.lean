/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:29:12 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.RegularBasis
public import CatLib.TensorCategory.CoendReconstruction.Bialgebra
public import CatLib.CategoryTheory.Abelian.RepresentedCoend

/-! # Characters of the coend and the orbit of the universal vector

When characters separate elements of the coend, the regular orbit is a
basis in every characteristic. This uses neither smoothness of a group
scheme nor algebraic closure of the ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory Limits MonoidalCategory MatrixCoefficient
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C]
    [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]
    [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

/-- Multiplicativity of a functional on matrix coefficients gives the two
monoidal naturality laws for its corresponding endomorphism. -/
theorem monoidal_of_character (χ : Coend F →ₐ[k] k) :
    NatTrans.IsMonoidal (recoverEnd F χ.toLinearMap).asHom := by
  constructor
  · apply (cancel_mono (η F)).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (η F).hom ((recover F χ.toLinearMap (𝟙_ C)).hom ((ε F).hom (1 : k))) =
      (η F).hom ((ε F).hom (1 : k))
    erw [recover_apply F χ.toLinearMap _ (η F).hom, ← one_eq_coeff, AlgHom.toLinearMap_apply, map_one]
    exact (ConcreteCategory.congr_hom (Functor.Monoidal.ε_η F) (1 : k)).symm
  · intro X Y
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    let b := Module.finBasis k (F.obj X)
    let c := Module.finBasis k (F.obj Y)
    apply (tensorBasis F X Y b c).repr.injective
    ext ⟨i,j⟩
    change (tensorBasis F X Y b c).coord (i,j)
      ((recover F χ.toLinearMap _).hom (tensorVector F X Y x y)) =
        (tensorBasis F X Y b c).coord (i,j) (tensorVector F X Y
          ((recover F χ.toLinearMap X).hom x) ((recover F χ.toLinearMap Y).hom y))
    erw [tensorBasis_coord, recover_apply, tensorForm_apply, recover_apply, recover_apply,
      ← coeff_mul_coeff]
    exact map_mul χ _ _

variable {F} [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] [RightRigidCategory C]
    (r : Representative F)

theorem Representative.orbit_spans
    (h : ∀ z : Coend F, (∀ χ : Coend F →ₐ[k] k, χ z = 0) → z = 0) :
    Submodule.span k (Set.range r.orbit) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro φ hφ
  have bij (X : C) : Function.Bijective (fun f : r.P ⟶ X => (F.map f).hom r.point) := by
    simp only [r.map_point]
    exact (r.e X).bijective
  apply (represented F r.point bij).injective
  rw [map_zero]
  apply h
  intro χ
  let a := (recoverEnd F χ.toLinearMap).asHom
  let : a.IsMonoidal := monoidal_of_character F χ
  have eq : φ (r.orbit (asTensorAut a)) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self _))
  change φ ((recover F χ.toLinearMap r.P).hom r.point) = 0 at eq
  rw [recover_apply] at eq
  exact eq

end CatLib.Tannaka
