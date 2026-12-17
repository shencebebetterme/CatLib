/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:34:36 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra
public import CatLib.TensorCategory.Reconstruction.ComparisonEquivalence
public import CatLib.HopfAlgebra.QuasiRep.Associator

/-! # Lifting the quasi-fiber comparisons to representations (EGNO 5.12.7)

The ordinary comparison equivalence uses only the underlying algebra of
natural endomorphisms. The reconstructed counit and coproduct make the two
given comparison maps into isomorphisms of representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

/-- The comparison functor of §5.2 with finite fibers supplied by `J`. -/
abbrev quasiComparison : C ⥤ FiniteModuleRep k (End F) :=
  letI := J.base.finite
  comparison k F

theorem quasiComparison_isEquivalence : (quasiComparison k F J).IsEquivalence := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.preservesFiniteColimits
  let := J.base.faithful
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact comparison_isEquivalence k F

omit [FiniteAbelianCategory k C] in
theorem quasiComparison_linear : (quasiComparison k F J).Linear k := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact comparison_linear k F

variable (hJ : J.IsNormalized)
local notation "Q" => quasiBialgebra k F J hJ
local notation "R" => quasiComparison k F J

/-- The specified unit comparison intertwines the counit and the action on the unit fiber. -/
def quasiComparisonUnitIso : (Q).unit ≅ (R).obj (𝟙_ C) :=
  FiniteModuleRep.isoMk J.unitIso (by
    intro a r
    change quasiUnitEquiv k F J ((Q).unit.ρ a r) =
      (a.asHom.app (𝟙_ C)).hom (quasiUnitEquiv k F J r)
    rw [QuasiBialgebra.unit_ρ_apply, quasi_app_unit]
    exact map_smul (quasiUnitEquiv k F J) (quasiCounit k F J a) r)

/-- The specified tensor comparison intertwines the coproduct action and the
evaluation action on the fiber of the tensor product. -/
theorem quasiComparison_tensor_comm (X Y : C) (a : End F) (t : F.obj X ⊗[k] F.obj Y) :
    (J.tensorIso.app (X, Y)).hom.hom (((Q).tensor ((R).obj X) ((R).obj Y)).ρ a t) =
      (a.asHom.app (X ⊗ Y)).hom ((J.tensorIso.app (X, Y)).hom.hom t) := by
  let M := (Q).tensor ((R).obj X) ((R).obj Y)
  let j := (J.tensorIso.app (X, Y)).hom.hom
  suffices h : j ∘ₗ M.ρ a = (a.asHom.app (X ⊗ Y)).hom ∘ₗ j from LinearMap.congr_fun h t
  refine TensorProduct.ext' fun x y => ?_
  have h := (Q).tensor_ρ_apply_tmul ((R).obj X) ((R).obj Y) a x y
  refine (congrArg j (h.trans (quasiComul_apply k F J a x y))).trans ?_
  exact (J.tensorIso.app (X, Y)).toLinearEquiv.apply_symm_apply _

/-- The natural tensor comparison lifted to finite representations. -/
def quasiComparisonTensorIso (X Y : C) :
    (Q).tensor ((R).obj X) ((R).obj Y) ≅ (R).obj (X ⊗ Y) :=
  FiniteModuleRep.isoMk (J.tensorIso.app (X, Y)) (quasiComparison_tensor_comm k F J hJ X Y)

/-- The associator acting on the three representations is the vector-space
associator followed by the action of the unit reconstructed in (5.20). -/
theorem quasiComparison_associator (X Y Z : C) :
    ((Q).associatorIso ((R).obj X) ((R).obj Y) ((R).obj Z)).hom.hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        (quasiAssociatorIso k F J X Y Z).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
  exact ((Q).associatorIso_hom_apply ((R).obj X) ((R).obj Y) ((R).obj Z) x y z).trans
    (quasiAssociator_apply k F J x y z)

/-- The two composites in the strong monoidal functor associativity axiom
agree after forgetting the action, precisely by the defining diagram (5.20). -/
theorem quasiComparison_associativity (X Y Z : C) :
    (J.tensorIso.app (X, Y)).hom ▷ F.obj Z ≫ (J.tensorIso.app (X ⊗ Y, Z)).hom ≫
      F.map (α_ X Y Z).hom =
    ((Q).associatorIso ((R).obj X) ((R).obj Y) ((R).obj Z)).hom.hom ≫
      F.obj X ◁ (J.tensorIso.app (Y, Z)).hom ≫ (J.tensorIso.app (X, Y ⊗ Z)).hom := by
  rw [quasiComparison_associator, Category.assoc]
  have h := quasiAssociator_diagram k F J X Y Z
  rw [quasiAssociator_app] at h
  simpa only [quasiLeftTriple, quasiRightTriple, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

end CatLib.FiberEnd
