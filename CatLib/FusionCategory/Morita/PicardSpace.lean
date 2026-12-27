/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:56:30 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardNerve
public import CatLib.TensorCategory.Center.PicardAutomorphisms
public import CatLib.AlgebraicTopology.CategoricalGroup.Third

@[expose] public section

/-! # The homotopy groups of the Picard space

No nondegeneracy condition on the braided category is needed. The
group of components is computed using the positive tensor product.
The isotropy of the regular module gives the second homotopy group.
-/

noncomputable section

namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory CategoricalGroup
open scoped CategoryTheory.Prod Classical
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

variable (k C)

/-- Passage from left module equivalence classes to the skeleton
respects the product represented by positive balanced functors. -/
def classSkeleton : PicardClasses k C ≃* Skeleton (PicardModule k C) := by
  let f : PicardClasses k C → Skeleton (PicardModule k C) :=
    Quotient.lift toSkeleton (fun M N h => by
      obtain ⟨a⟩ := (nonempty_hom_iff M N).mpr (Quotient.sound h)
      exact toSkeleton_eq_toSkeleton_iff.mpr ⟨asIso a⟩)
  refine { toEquiv := Equiv.ofBijective f ⟨?_,?_⟩, map_mul' := ?_ }
  · intro a b
    refine Quotient.inductionOn₂ a b fun M N h => ?_
    obtain ⟨i⟩ := (toSkeleton_eq_toSkeleton_iff (X := M) (Y := N)).mp h
    exact (nonempty_hom_iff M N).mp ⟨i.hom⟩
  · exact fun m => ⟨((fromSkeleton _).obj m).cls, toSkeleton_fromSkeleton_obj m⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun M N => ?_
    change f (M.cls * N.cls) = toSkeleton M * toSkeleton N
    rw [← product_class]
    exact Skeleton.toSkeleton_tensorObj M N


local notation "B" => space k C

theorem fundamentalGroup :
    Nonempty (HomotopyGroup.Pi 1 (B).right (B).pt ≃* PicardClasses k C) :=
  ((pentagon k C).fundamentalGroup (vertex k C)).map fun e => e.trans (classSkeleton k C).symm

theorem second :
    Nonempty (HomotopyGroup.Pi 2 (B).right (B).pt ≃* (Skeleton C)ˣ) :=
  ((pentagon k C).second (vertex k C)).map fun e => e.trans (autEquiv (𝟙_ (PicardModule k C)))

theorem third :
    Nonempty (HomotopyGroup.Pi 3 (B).right (B).pt ≃* kˣ) :=
  (pentagon k C).third (vertex k C)

theorem higher (n : ℕ) (hn : 4 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (B).right (B).pt) :=
  (pentagon k C).higher_of_four_le (vertex k C) n hn

end CatLib.PicardModule
