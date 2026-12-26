/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:23:41 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.TensorCategory.DavydovYetter.Hopf.XiUnitExt
public import CatLib.HopfAlgebra.FiniteModuleRep.PrincipalQuotient
public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalTwist
public import CatLib.CategoryTheory.Homological.Relative.TensorPowers

/-! # The principal block formula for Davydov–Yetter cohomology (FGS Corollary 5.8)
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open QuasitriangularStructure
open scoped ModuleCat
local notation "T" => H ⊗[k] H
variable (q : QuasitriangularStructure k H)
variable (hq : q.IsFactorizable)
local notation "T₀" => FiniteModuleRep k (T)
local notation "H₀" => FiniteModuleRep k H
local notation "U" => FiniteModuleRep.restrict k (Bialgebra.comulAlgHom k H)
local notation "a" => Diagonal.adjunction k H
local notation "I" => FiniteModuleRep.unit k (T)
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "P" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "O" => 𝟙_ (Z)
open Module AllowableExact
variable {X : FiniteModuleRep k (H ⊗[k] H)} (r : Retract X (Diagonal.regularBimodule k H))
  (c : IsRelativeCover (FiniteModuleRep.restrict k (Bialgebra.comulAlgHom k H))
    (r.i ≫ Diagonal.augmentation k H))
  (i : FiniteModuleRep.unit k (H ⊗[k] H) ⟶ X) [Mono i]
local notation "p₀" => r.i ≫ Diagonal.augmentation k H
local notation "K" => kernel (p₀)
local notation "N" => cokernel i
local notation "DY" => fun n => HomologicalComplex.homology (Bar.complex k (P) (O) (O)) n

include c hq in
/-- For every degree `n+1`, use the `n`th tensor power of the quotient by
the unique unit submodule. The additive identity avoids truncated subtraction. -/
theorem principal_finrank (n : ℕ) :
    finrank k ((DY) (n+1)) + finrank k (X ⟶ powers (N) n) =
      finrank k ((K) ⟶ powers (N) n) + finrank k ((I) ⟶ powers (N) n) := by
  let := CatLib.FiniteModuleRep.finiteRigid (k := k) (H := T)
  let := Diagonal.monoidal k H q
  rw [(xiUnitExt k H q hq (n+1)).finrank_eq]
  exact c.sequence.finrank_powers (a) k c.projective
    (Diagonal.principalQuotient k H r q c hq i) n

include hq in
/-- All the inputs to the dimension formula exist for any factorizable
finite-dimensional Hopf algebra. A single choice works in every degree. -/
theorem exists_principal_formula :
    ∃ (Q : T₀) (s : Retract Q (Diagonal.regularBimodule k H)),
      IsRelativeCover (U) (s.i ≫ Diagonal.augmentation k H) ∧
      ∃ j : (I) ⟶ Q, ∃ _ : Mono j, ∀ n : ℕ,
        finrank k ((DY) (n+1)) + finrank k (Q ⟶ powers (cokernel j) n) =
          finrank k (kernel (s.i ≫ Diagonal.augmentation k H) ⟶ powers (cokernel j) n) +
            finrank k ((I) ⟶ powers (cokernel j) n) := by
  obtain ⟨Q, s, hs⟩ := Diagonal.exists_block_cover k H
  obtain ⟨S, ⟨e⟩, _⟩ := Diagonal.principal_unit k H s q hs hq
  exact ⟨Q, s, hs, e.hom ≫ S.arrow, inferInstance, principal_finrank k H q hq s hs _⟩

end CatLib.DavydovYetter.Hopf
