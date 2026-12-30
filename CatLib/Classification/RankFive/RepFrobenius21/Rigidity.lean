/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:19:22 +08:00
-/
module

public import CatLib.Classification.RankFive.RepFrobenius21.TensorClasses
public import CatLib.FusionCategory.Grading.PrimeBraiding
public import CatLib.Classification.RankFive.Integral.UniqueChoices
public import CatLib.TensorCategory.Ribbon.UniqueBraiding

/-! # Uniqueness of the crossing on the order-twenty-one tensor category

A central embedding of index seven detects actual symmetries. Every
fully faithful strong monoidal functor into a braided category therefore
respects the given crossing. If both sides carry a ribbon structure it
also preserves the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepFrobenius21
open CategoryTheory MonoidalCategory FusionTable FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 960000

local notation "Frob" => IntegralRule.repFrobenius21
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (Frob).table)
include h

/-- The crossing is unique on the fixed tensor category, before
passing to any quotient by autoequivalences. -/
theorem unique_choices :
    Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨H,group,finite,card,pt,J,b,f,l,full,faithful⟩ :=
    support.central_embedding_of_prime_product h Nat.prime_three (by decide : Nat.Prime 7)
      (by decide) (unitOrder h) ((Frob).total h)
  refine (Frob).unique_choices h support ((admits_symmetry h).map fun s => s.toBraidedCategory) ?_
  exact Deequivariantization.braiding_unique_of_prime_quotient support h (by decide : Nat.Prime 7)
    (by decide) (H := H) (by rw [card,(Frob).total h]; norm_num [IntegralRule.order])
    pt J (fun X Y => symmetric h X Y)

variable {D : Type*} [Category* D] [MonoidalCategory D] [d : BraidedCategory D]
    [b : BraidedCategory C]

/-- The given tensorator respects the two crossings. -/
theorem preserves_crossing
    (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful] (X Y : C) : PreservesCrossing F X Y := by
  let := (unique_choices h).1.some
  exact preservesCrossing_of_unique_braiding F X Y

/-- No choice of compatible ribbon lift of the functor is needed. -/
theorem preserves_twist
    [RightRigidCategory D] (r : RibbonStructure C) (s : RibbonStructure D)
    (F : C ⥤ D) [m : F.Monoidal] [F.Full] [F.Faithful] (X : C) :
    F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X) := by
  let := support.unique_pivot h
  let := (unique_choices h).1.some
  exact r.map_of_unique_choices s F X

end CatLib.RankFive.RepFrobenius21
