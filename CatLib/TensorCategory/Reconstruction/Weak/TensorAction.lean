/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:16:01 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Bialgebra
public import CatLib.TensorCategory.Reconstruction.Weak.TensorSplitting
public import CatLib.HopfAlgebra.Weak.Tensor

/-! # The transported tensor product is the image of Δ(1)

For arbitrary representations M and N the ordinary tensor action of Δ(a)
is the composite of merging, acting by a on the transported tensor product,
and splitting. Evaluating at one identifies the resulting image; applying
the identity at all a gives the intertwining condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)] [F.Faithful]

attribute [local instance] monoidalCategory
local notation "E" => equivalence k F
local notation "R" => FiniteModuleRep k (End F)
local notation "G" => Equivalence.inverse (equivalence k F)

variable [F.LaxMonoidal] [F.OplaxMonoidal]
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

attribute [local instance] coalgebra

omit [F.Faithful] [PreservesFiniteColimits F] in
/-- On a pair of fibers, the split action of a is exactly the action of Δ(a). -/
theorem tensorAction_comparison (X Y : C) (a : End F) :
    μ F X Y ≫ a.asHom.app (X ⊗ Y) ≫ δ F X Y =
    ModuleCat.ofHom (((comparison k F).obj X).tensorAction ((comparison k F).obj Y)
      (comul k F a)) := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  exact (comul_apply k F a x y).symm.trans
    (FiniteModuleRep.tensorAction_apply_tmul ((comparison k F).obj X)
      ((comparison k F).obj Y) (comul k F a) x y).symm

omit [MonoidalCategory C] [F.LaxMonoidal] [F.OplaxMonoidal] in
/-- The counit isomorphisms intertwine every two-tensor. -/
theorem tensorAction_fiberIso (M N : R) (t : End F ⊗[k] End F) :
    ModuleCat.ofHom (((comparison k F).obj ((G).obj M)).tensorAction
      ((comparison k F).obj ((G).obj N)) t) ≫
        ((fiberIso k F M).hom ⊗ₘ (fiberIso k F N).hom) =
    ((fiberIso k F M).hom ⊗ₘ (fiberIso k F N).hom) ≫ ModuleCat.ofHom (M.tensorAction N t) :=
  ModuleCat.hom_ext (QuasiBialgebra.tensorAction_naturality t
    ((E).counitIso.app M).hom ((E).counitIso.app N).hom).symm

/-- The action of the coproduct on arbitrary modules. -/
theorem merge_action_split (M N : R) (a : End F) :
    merge k F M N ≫ ModuleCat.ofHom ((M ⊗ N).ρ a) ≫ split k F M N =
      ModuleCat.ofHom (M.tensorAction N (comul k F a)) := by
  change (((fiberIso k F M).inv ⊗ₘ (fiberIso k F N).inv) ≫ μ F ((G).obj M) ((G).obj N)) ≫
    a.asHom.app ((G).obj M ⊗ (G).obj N) ≫ δ F ((G).obj M) ((G).obj N) ≫
    ((fiberIso k F M).hom ⊗ₘ (fiberIso k F N).hom) = _
  rw [Category.assoc, ← Category.assoc (a.asHom.app _), ← Category.assoc (μ F _ _),
    tensorAction_comparison, tensorAction_fiberIso, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- The resulting projector is the action of Δ(1), as in EGNO 7.23.5. -/
theorem merge_split (M N : R) :
    merge k F M N ≫ split k F M N = ModuleCat.ofHom (M.tensorAction N (comul k F 1)) := by
  have e := merge_action_split k F M N 1
  rw [map_one] at e
  exact e

variable [IsSeparableFrobenius F]

/-- The inclusion intertwines a on the product with Δ(a) on ordinary tensors. -/
theorem split_action (M N : R) (a : End F) :
    split k F M N ≫ ModuleCat.ofHom (M.tensorAction N (comul k F a)) =
      ModuleCat.ofHom ((M ⊗ N).ρ a) ≫ split k F M N := by
  rw [← merge_action_split, split_merge_assoc]

end CatLib.FiberEnd.Weak
