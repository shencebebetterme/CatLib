/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:02:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionSquare
public import CatLib.TensorCategory.Module.IdentityEquivalence

/-! # Restricting module actions along a triangle of tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal IdentityLineator
variable {B D E : Type*} [Category* B] [Category* D] [Category* E]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory E]
    (F : B ⥤ E) (G : D ⥤ E) (H : B ⥤ D) [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (z : H ⋙ G ≅ F) [z.hom.IsMonoidal]
    (N : Type*) [Category* N] [MonoidalLeftAction E N]

set_option quotPrecheck false
local notation "S" => action F N
local notation "T" => (letI := action G N; action H N)

/-- A triangle of tensor functors gives an equivariant identity between
the one-step and two-step restricted actions. -/
def triangle : Comparison (S) := by
  let U := curriedActionMop E N
  let e := Functor.isoWhiskerRight z U
  have t : NatTrans.IsMonoidal (show H ⋙ G ⋙ U ⟶ F ⋙ U from e.hom) := by
    have eq : (show H ⋙ G ⋙ U ⟶ F ⋙ U from e.hom) =
        (Functor.associator H G U).inv ≫ Functor.whiskerRight z.hom U := by
      ext X
      simp [e]
    rw [eq]
    infer_instance
  exact ⟨T, @ofMonoidal B N _ _ _ (S) (T) e t⟩

end CatLib.RestrictAction
