/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:22:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.PrincipalDual
public import CatLib.CategoryTheory.Homological.Relative.SelfDualCover

/-! # The unique unit submodule and the quotient of the principal block
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra QuasitriangularStructure
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "E" => augmentation k H
open Module


variable {X : FiniteModuleRep k (H ⊗[k] H)} (r : Retract X (regularBimodule k H))
variable (q : QuasitriangularStructure k H)
variable (c : IsRelativeCover (restrict k (Bialgebra.comulAlgHom k H)) (r.i ≫ augmentation k H))
variable (hq : q.IsFactorizable)
local notation "p₀" => r.i ≫ E
local notation "K" => kernel (p₀)
local notation "d₀" => Classical.choice (principal_self_dual k H r q c hq)

include c hq in
theorem principal_unit_rank : finrank k (I ⟶ X) = 1 := by
  let := finiteTensorCategory (finite_antipode_bijective k (B))
  have h := (block_cover_iff k H r).mp c
  exact SelfDualCover.rank k (d₀) (block_rank k H r h.1 h.2)

include c hq in
/-- FGS Proposition 5.7. There is exactly one subobject isomorphic to
the trivial module over the tensor square. -/
theorem principal_unit : ∃! S : Subobject X, Nonempty ((I) ≅ (S : T)) := by
  let := finiteTensorCategory (finite_antipode_bijective k (B))
  let : Simple (𝟙_ (T)) := RingCategory.simpleUnit k
  have h := (block_cover_iff k H r).mp c
  exact SelfDualCover.unique_unit k c.sequence.exact (d₀) (block_rank k H r h.1 h.2)

/-- FGS Proposition 5.7, with any embedding of the unit. -/
def principalQuotient (i : I ⟶ X) [Mono i] :
    cokernel i ≅ FiniteModuleRep.dual (K) := by
  let := finiteTensorCategory (finite_antipode_bijective k (B))
  let : Simple (𝟙_ (T)) := RingCategory.simpleUnit k
  have h := (block_cover_iff k H r).mp c
  exact SelfDualCover.quotientOfMono k c.sequence.exact (d₀)
    (block_rank k H r h.1 h.2) i

end Diagonal

end CatLib.FiniteModuleRep
