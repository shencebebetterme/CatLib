/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:29:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Hopf
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Counit


/-! # Recovering a twist from a regular Galois coalgebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [HopfAlgebra k H]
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
open HopfAlgebra

variable (k H)

/-- A unit solution, without imposing either partial counit. -/
abbrev Solution := {x : (T₂)ˣ // TwistEquation k x}

/-- The hypothesis on the coproduct in §8, together with the Galois condition.
The counit is unrestricted. -/
abbrev RegularGalois :=
  {c : Coalgebra k H // Equivariant c.comul ∧ Function.Bijective (canonical c.comul)}

variable {k H}

/-- The one-sided construction. -/
def ofSolution (x : Solution k H) : RegularGalois k H :=
  ⟨coalgebra x.val x.property, right_equivariant _, galois _⟩

theorem ofSolution_comul (x : Solution k H) (a : H) :
    (ofSolution x).val.comul a = Δ a * x.val.inv := rfl

theorem ofSolution_counit (x : Solution k H) (a : H) :
    (ofSolution x).val.counit a = (weight x.val).val * ε a := rfl

theorem recoverable (c : RegularGalois k H) : IsUnit (c.val.comul 1) :=
  (galois_iff c.property.1).mp c.property.2

/-- Take the inverse of the value of the coproduct at the regular generator. -/
def recover (c : RegularGalois k H) : Solution k H :=
  ⟨(recoverable c).unit⁻¹, (coassoc_inv _).mp (by
    change Coassociative (right (c.val.comul 1))
    rw [← eq_right c.property.1]
    exact fun a => LinearMap.congr_fun c.val.coassoc a)⟩

theorem recover_inv (c : RegularGalois k H) : (recover c).val.inv = c.val.comul 1 := rfl

@[simp] theorem recover_ofSolution (x : Solution k H) : recover (ofSolution x) = x := by
  apply Subtype.ext
  apply inv_injective
  exact Units.ext (right_one x.val.inv)

@[simp] theorem ofSolution_recover (c : RegularGalois k H) : ofSolution (recover c) = c :=
  Subtype.ext (coalgebra_ext _ _ (eq_right c.property.1).symm)

/-- The inverse formula determines the entire coalgebra, including its counit. -/
def regularEquiv (k H : Type u) [CommRing k] [Ring H] [HopfAlgebra k H] :
    Solution k H ≃ RegularGalois k H :=
  ⟨ofSolution,recover,recover_ofSolution,ofSolution_recover⟩

theorem counit_regular (c : RegularGalois k H) (a : H) :
    c.val.counit a = (weight (recover c).val).val * ε a := by
  nth_rw 1 [← ofSolution_recover c]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar.Galois
