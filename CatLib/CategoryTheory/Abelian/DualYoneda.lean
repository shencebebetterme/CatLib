/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:37:09 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteVectorDual
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Dualized representable functors as finite vector probes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped Classical
set_option maxHeartbeats 600000
universe l v
variable {k : Type v} [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
set_option backward.isDefEq.respectTransparency false
namespace FiniteVectorDual

/-- Linear duality, leaving infinite-dimensional inputs available. -/
def dualize (k : Type v) [Field k] : (ModuleCat.{v} k)ᵒᵖ ⥤ ModuleCat.{v} k where
  obj V := ModuleCat.of k (Module.Dual k V.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance dualize_additive : (dualize k).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    exact map_add (show Module.Dual k _ from φ) _ _

instance dualize_linear : (dualize k).Linear k where
  map_smul _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    exact map_smul (show Module.Dual k _ from φ) _ _

/-- The functor X ↦ Hom(X,Z)*. -/
def probe (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    (Z : C) : C ⥤ ModuleCat.{v} k :=
  ((linearYoneda k C).obj Z).rightOp ⋙ dualize k

theorem probe_exact (Z : C) : rightExactLinear k C (ModuleCat.{v} k) (probe k Z) := by
  let H := (linearYoneda k C).obj Z
  let : PreservesFiniteLimits (H ⋙ forget (ModuleCat.{v} k)) :=
    inferInstanceAs (PreservesFiniteLimits (yoneda.obj Z))
  let : PreservesFiniteLimits H :=
    preservesFiniteLimits_of_reflects_of_preserves H (forget (ModuleCat.{v} k))
  let := preservesFiniteColimits_rightOp H
  let (M : (ModuleCat.{v} k)ᵒᵖ) : Projective M :=
    Injective.injective_iff_projective_op.mp (DeligneTensorProduct.vector_injective M.unop)
  let : PreservesFiniteColimits (dualize k) := (exact_of_all_projective _).2
  let : H.rightOp.Linear k := { map_smul f r := Quiver.Hom.unop_inj (H.map_smul r f.op) }
  exact ⟨inferInstanceAs (PreservesFiniteColimits (H.rightOp ⋙ dualize k)),
    inferInstanceAs ((H.rightOp ⋙ dualize k).Linear k)⟩

theorem probe_map (Z : C) {X Y : C} (f : X ⟶ Y) (φ : Module.Dual k (X ⟶ Z)) (g : Y ⟶ Z) :
    (show Module.Dual k (Y ⟶ Z) from ((probe k Z).map f).hom φ) g = φ (f ≫ g) := rfl

def represented [LocallyFinite k C] (Z : C) : FiniteVectorDual k C :=
  ⟨⟨probe k Z,probe_exact Z⟩,fun X => inferInstanceAs (FiniteDimensional k (Module.Dual k (X ⟶ Z)))⟩

end FiniteVectorDual
end CatLib
