/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:17:02 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.TensorAction

/-! # Identification of weak tensor products, EGNO 7.23.11

The identification with the image of Δ(1) is natural in *all* finite
modules. It intertwines the action of End F with the restriction of
the ordinary action through Δ.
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

variable [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]
open scoped TensorProduct

attribute [local instance] coalgebra
local notation "H" => isWeakBialgebra k F

theorem split_merge_apply (M N : R) (x : (M ⊗ N).V) :
    (merge k F M N).hom ((split k F M N).hom x) = x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (split_merge k F M N)

omit [IsSeparableFrobenius F] in
theorem merge_split_apply (M N : R) (z : M.V ⊗[k] N.V) :
    (split k F M N).hom ((merge k F M N).hom z) = M.tensorAction N (comul k F 1) z :=
  congrArg (fun f => ModuleCat.Hom.hom f z) (merge_split k F M N)

/-- The transported tensor space is the image of Δ(1), via the split inclusion. -/
def tensorSpaceEquiv (M N : R) :
    (M ⊗ N).V ≃ₗ[k] WeakBialgebra.tensorSpace M N where
  toFun x := ⟨(split k F M N).hom x, (split k F M N).hom x, by
    change M.tensorAction N (comul k F 1) _ = _
    rw [← merge_split_apply, split_merge_apply]⟩
  invFun z := (merge k F M N).hom z.val
  left_inv := split_merge_apply k F M N
  right_inv z := Subtype.ext ((merge_split_apply k F M N z.val).trans
    ((H).act_one_tensorSpace M N z.property))
  map_add' x y := Subtype.ext (map_add (split k F M N).hom x y)
  map_smul' r x := Subtype.ext (map_smul (split k F M N).hom r x)

/-- The tensor product isomorphism in representations, with action restricted from Δ. -/
def tensorIso (M N : R) : M ⊗ N ≅ (H).tensor M N :=
  FiniteModuleRep.isoMk (tensorSpaceEquiv k F M N).toModuleIso fun a x =>
    Subtype.ext (congrArg (fun f => ModuleCat.Hom.hom f x) (split_action k F M N a).symm)

theorem tensorIso_hom_apply (M N : R) (x : (M ⊗ N).V) :
    ((tensorIso k F M N).hom.hom.hom x).val = (split k F M N).hom x := rfl

theorem tensorIso_inv_apply (M N : R) (z : WeakBialgebra.tensorSpace M N) :
    (tensorIso k F M N).inv.hom.hom z = (merge k F M N).hom z.val := rfl

/-- On the images of Δ(1), morphisms are the restrictions of ordinary tensor maps. -/
@[reassoc] theorem tensorIso_natural {M M' N N' : R} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ (tensorIso k F M' N').hom =
      (tensorIso k F M N).hom ≫ (H).tensorMap f g :=
  FiniteModuleRep.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (congrArg (fun t => ModuleCat.Hom.hom t x) (split_natural k F f g).symm)))

end CatLib.FiberEnd.Weak
