/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:47:47 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Balance

/-! # Preservation of the Drinfeld power itself under a twist -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

open CategoryTheory MonoidalCategory BraidingPeriod FiniteModuleRep
local notation "C" => Center (FiniteModuleRep k H)
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor
set_option maxHeartbeats 900000
local notation "Δ" => Bialgebra.comulAlgHom k (B)

variable [CharZero k] {H} {A : Type u} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

theorem map_power (F : Center (FiniteModuleRep k H) ⥤ Center (FiniteModuleRep k A))
    [F.Braided] [F.IsEquivalence] {n : ℕ} (d : qexp k H ∣ n) (e : qexp k A ∣ n)
    (X : C) :
    F.map (drinfeldApp k H d X).asHom = (drinfeldApp k A e (F.obj X)).asHom := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  rw [← balance_unique k H d (Balance.pull F (balance k A e)) X]
  exact Balance.pullApp_map F (balance k A e) X

def whiskerEquiv {C₀ D₀ : Type*} [Category* C₀] [Category* D₀] (G : C₀ ⥤ D₀)
    [G.IsEquivalence] (V : D₀ ⥤ ModuleCat.{u} k) : End V ≃ₐ[k] End (G ⋙ V) := by
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj G
  let f : End V →ₐ[k] End (G ⋙ V) := {
    toFun a := End.of (W.map a.asHom)
    map_one' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    map_zero' := rfl
    commutes' _ := rfl }
  refine AlgEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply End.ext
    apply W.map_injective
    exact congrArg End.asHom h
  · intro b
    let t : W.obj V ⟶ W.obj V := b.asHom
    exact ⟨End.of (W.preimage t), End.ext (W.map_preimage t)⟩

variable {k} {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

/-- The double algebra identification given by restriction along the
braided center equivalence. The underlying fiber spaces agree definitionally. -/
def doubleEquiv :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    reconstructed k (TwistedBy J) ≃ₐ[k] reconstructed k H := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := retagMonoidal J hJ
  let G := FusionCenter.mapEquivalence (retagEquivalence J).functor
  exact whiskerEquiv k G (fiber k (TwistedBy J))

/-- Etingof–Gelaki Theorem 3.3, including the identity of the powers
under the algebra isomorphism of the doubles. -/
theorem twist_power {n : ℕ} (d : qexp k H ∣ n) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    doubleEquiv hJ ((quasitriangular k (TwistedBy J)).drinfeldUnit.val ^ n) = (U)^n := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  let := retagMonoidal J hJ
  let G := FusionCenter.mapEquivalence (retagEquivalence J).functor
  have e : qexp k (TwistedBy J) ∣ n := by rw [QuasiExponent.twist hJ]; exact d
  apply End.ext
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  change (((quasitriangular k (TwistedBy J)).drinfeldUnit.val ^ n).asHom.app (G.obj X)).hom =
    (((U)^n).asHom.app X).hom
  rw [← drinfeldApp_apply k (TwistedBy J) e,← drinfeldApp_apply k H d]
  exact congrArg (fun f : G.obj X ⟶ G.obj X => f.f.hom.hom) (map_power k G d e X).symm

end CatLib.QuasiExponent
