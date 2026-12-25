/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:40:42 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Comparison


/-! # The pointed map on representatives and on pairs of modules
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "ι" => BialgHom.id k H
local notation "A" => units (algebra k H)
local notation "B" => units (invariants (BialgHom.id k H))
local notation "j" => embed (BialgHom.id k H)
local notation "I" => 𝟭 (Modules k H)

variable (k H)

/-- The underlying tensor-square automorphism. -/
def underlyingTwo : Aut (TensorNerve.power I 2) →* Aut (TensorNerve.power U 2) :=
  ((groupComparison k H).app ⦋2⦌).toMonoidHom.comp
    (((j).app ⦋2⦌).hom.comp ((toInvariant k H).app ⦋2⦌).toMonoidHom)

variable {k H}

theorem underlyingTwo_end (x : Aut (TensorNerve.power I 2)) :
    (underlyingTwo k H x).toEnd = endPower U 2 k (inclusion 𝒱 ι _
      ((endPower I 2 k).symm x.toEnd)) := by
  let s := (endPower I 2 k).symm x.toEnd
  change endPower U 2 k
    (equiv k H 2 (restrictEquiv ι 2 s).val) = _
  rw [restrictEquiv_forget]

/-- On each pair of modules it simply forgets the intertwining condition. -/
theorem underlyingTwo_app (x : Aut (TensorNerve.power I 2)) (X : Fin 2 → Modules k H) :
    (underlyingTwo k H x).asIso.hom.app X = hom (x.asIso.hom.app X) := by
  change (underlyingTwo k H x).toEnd.asHom.app X = hom (x.toEnd.asHom.app X)
  rw [underlyingTwo_end]
  obtain ⟨t,ht⟩ := (endPower I 2 k).surjective x.toEnd
  rw [← ht, AlgEquiv.symm_apply_apply, endPower_app, endPower_app, inclusion_app]
  rfl

theorem underlyingTwo_cycle (x : Aut (TensorNerve.power I 2)) (h : Cycle (powerGroup I) x) :
    Cycle (powerGroup U) (underlyingTwo k H x) :=
  ((groupComparison k H).cycle_iff _).mpr
    (map_cycle j (((toInvariant k H).cycle_iff _).mpr h))

theorem forgetH_mk
    (x : cycles (group_two_commutative (Modules k H)) (m := 2) (le_refl 2)) :
    forgetH k H (QuotientGroup.mk x) =
      Cosimplicial.classOf (group_one_commutative U) (le_refl 1)
        ⟨underlyingTwo k H x.val, underlyingTwo_cycle x.val x.property⟩ := rfl

end CatLib.ModuleObjects.Diagonal.Bar.Outer
