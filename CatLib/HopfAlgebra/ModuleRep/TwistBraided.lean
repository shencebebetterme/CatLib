/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:57:30 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Braided
public import CatLib.HopfAlgebra.ModuleRep.TwistEquivalence
public import CatLib.HopfAlgebra.ModuleRep.Modules

/-! # EGNO 8.3.14: the braided equivalence of module categories under a twist -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorLeg TwistedBy
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H) {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

/-- Naturality of the braided comparison, on every vector of every module. -/
theorem twist_cross (X Y : ModuleRep k H) (t : X.V ⊗[k] Y.V) :
    cross X Y q.R.val (X.tensorAction Y J.val t) =
      Y.tensorAction X J.val (cross X Y (twistR J q.R).val t) := by
  let r := twistR J q.R
  have eq : q.R * J = flipUnit J * r := by simp [r, twistR, ← mul_assoc]
  change TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val (X.tensorAction Y J.val t)) = _
  calc
    _ = TensorProduct.comm k X.V Y.V (X.tensorAction Y (q.R * J).val t) := by simp [map_mul]
    _ = TensorProduct.comm k X.V Y.V
        (X.tensorAction Y (flipUnit J).val (X.tensorAction Y r.val t)) := by rw [eq]; simp [map_mul]
    _ = _ := by
      rw [swap_action]
      exact congrArg (fun z => Y.tensorAction X z _) (congrArg Units.val (flipUnit_flipUnit J))

/-- The equivalence that fixes objects and maps is strong braided monoidal.
Its tensorator is the action of J, and its inverse acts by J⁻¹. -/
@[instance_reducible] def twistBraided :
    letI := hopfAlgebra hJ
    letI := braidedCategory q
    letI := braidedCategory (q.twist hJ)
    (retagEquivalence J).functor.Braided := by
  letI := hopfAlgebra hJ
  letI := braidedCategory q
  letI := braidedCategory (q.twist hJ)
  letI := twistMonoidal J hJ
  exact { braided X Y := hom_ext (ModuleCat.hom_ext (LinearMap.ext (twist_cross q X Y))) }

end CatLib.ModuleRep
