/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:10:54 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Maschke
public import CatLib.TensorCategory.Equivariantization.FPDim
public import CatLib.TensorCategory.ExactSequence.HopfPresentation
public import CatLib.TensorCategory.ExactSequence.Centrality.EquivariantCriterion

/-! # The orbit sum as a faithful normal cocommutative Hopf monad -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory EquivariantObject
open scoped Bimonad FiniteFunctions
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u

namespace TensorFunctor

theorem forget_equivariantization (k : Type*) [Field k] (G : Type) [Group G]
    (D : Type (u+1)) [Category.{u} D] [TensorCategory k D] [CategoricalGroupAction G D]
    [TensorGroupAction k G D] :
    letI := EquivariantObject.isTensorCategory k G D
    letI := TensorCategory.ofExisting k (EquivariantObject G D)
    Equivariantization k (EquivariantObject.forget G D) G := by
  let := EquivariantObject.isTensorCategory k G D
  let := TensorCategory.ofExisting k (EquivariantObject G D)
  let F := EquivariantObject.forget G D
  exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,𝟭 _,𝟭 _,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    F.leftUnitor ≪≫ F.rightUnitor.symm,
    inferInstanceAs (F.leftUnitor.hom ≫ F.rightUnitor.inv).IsMonoidal⟩

end TensorFunctor

namespace EquivariantObject
open TensorFunctor CategoricalGroupAction
variable (G : Type) [Group G] [Finite G] (C : Type (u+1)) [Category.{u} C]
  [CategoricalGroupAction G C]

section
variable [Abelian C]

/-- The orbit sum on objects and on morphisms, with its monad from induction. -/
theorem orbit_sum {X Y : C} (f : X ⟶ Y) :
    (inductionAdjunction G C).toMonad.map f =
      biproduct.map (f := orbit G X) (g := orbit G Y) (fun g => (act C g).map f) := rfl

end

variable (k : Type u) [Field k] [TensorCategory k C] [TensorGroupAction k G C]
local notation "U" => EquivariantObject.forget G C
local notation "a" => inductionAdjunction G C

/-- Bruguières–Natale, Theorem 4.21. The comparison in `Presented` is linear
and monoidal over C. The coend is that of the actual kernel of the forgetful
functor. See also `semisimple_monad` for the order test. -/
theorem orbit_monad :
    letI := isTensorCategory k G C
    letI := TensorCategory.ofExisting k (EquivariantObject G C)
    letI : IsTensorFunctor k (U) := { exactSeq := fun _ h => h.map_of_exact _ }
    letI := (a).leftAdjointOplaxMonoidal
    TensorExactSequence.Presented k (i := (tensorKernel (U)).ι) (a) ∧
    PreservesFiniteLimits (a).toMonad.toFunctor ∧ Bimonad.Cocommutative (a).toMonad ∧
    ∃ (n : IsNormalTensorFunctor (U)) (d : DominantBySubobjects (U)),
      Nonempty ((kernelHopf k (a) n d).val ≃ₐc[k] (G → k)) := by
  let := isTensorCategory k G C
  let := TensorCategory.ofExisting k (EquivariantObject G C)
  let : IsTensorFunctor k (U) := { exactSeq := fun _ h => h.map_of_exact _ }
  let := (a).leftAdjointOplaxMonoidal
  let b := coinductionAdjunction G C
  have h := forget_equivariantization k G C
  have n := h.normal k (a)
  have d := h.dominant k
  refine ⟨(TensorExactSequence.of_kernel n d).present k (a), ?_,
    (crossing_iff_cocommutative k (a) b n).mp
      (trivial_crossing_of_swap k (a) b n (h.canSwap k)), n,d,h.coordinates k (a) n d⟩
  let := b.isRightAdjoint
  let := (a).isRightAdjoint
  exact inferInstanceAs (PreservesFiniteLimits (induction G C ⋙ (U)))

end EquivariantObject
end CatLib
