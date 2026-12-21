/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:11:19 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.ModularFunction
public import CatLib.TensorCategory.FiniteHopfMonad

/-! # The modular object of a tensor category of internal modules

The underlying algebra determines the monad and the augmentation determines
the tensor unit. Only one invertible fusion operator is needed. In particular
the formula does not depend on the rest of the comonoidal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory MonoidalCategory Category Limits RightModules Radford Bimonad
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {A : Mon C} {e : A ⟶ Mon.trivial C} {I : C} (d : Integral e I)
    [IsBimonad (rightModuleMonad A.X)]
    (h : RightFusionInvertible (rightModuleMonad A.X))
    (u : Functor.OplaxMonoidal.η (rightModuleMonad A.X).toFunctor =
      (𝟙_ C) ◁ e.hom ≫ (ρ_ (𝟙_ C)).hom)

local notation "T" => rightModuleMonad A.X

def trivialIso : trivial e ≅ Bimonad.unit T := by
  refine Monad.Algebra.isoMk (Iso.refl _) ?_
  rw [Iso.refl_hom,(T).map_id,id_comp,comp_id,restrictCharacter_action]
  exact u

def unitPair :
    letI := finiteAlgebras k (T) h
    ProjectiveNakayama.Pair k (trivial e) (modular k (RightModules A.X)) := by
  let := finiteAlgebras k (T) h
  let i : trivial e ≅ 𝟙_ (RightModules A.X) := trivialIso k u
  let p := modularPair k (RightModules A.X)
  exact {
    form P _ := p.form P ≪≫ₗ (Linear.homCongr k i (Iso.refl P)).dualMap
    natural := by
      intro P Q _ _ f g x
      change p.form P (f ≫ g) ((i.inv ≫ x) ≫ 𝟙 P) =
        p.form Q g ((i.inv ≫ (x ≫ f)) ≫ 𝟙 Q)
      rw [p.natural,comp_id,comp_id,assoc] }

include d h u in
theorem Integral.invertible_of_fusion : IsTensorInvertible I := by
  let := finiteAlgebras k (T) h
  exact d.invertible (unitPair k h u)
    ((modular_invertible k (RightModules A.X)).map (T).forget)

include u in
theorem Integral.module_formula {χ : A ⟶ Mon.trivial C} (w : d.Character χ) :
    letI := finiteAlgebras k (T) h
    Nonempty (modular k (RightModules A.X) ≅
      (restrictCharacter A χ).obj (modular k C ⊗ (Iᘁ : C))) :=
  d.formula (unitPair k h u) χ w

include u in
theorem module_formula :
    letI := finiteAlgebras k (T) h
    ∃ (I : C) (d : Integral e I) (χ : A ⟶ Mon.trivial C),
      IsTensorInvertible I ∧ d.Character χ ∧
        Nonempty (modular k (RightModules A.X) ≅
          (restrictCharacter A χ).obj (modular k C ⊗ (Iᘁ : C))) := by
  obtain ⟨I,⟨a⟩⟩ := exists_integral e
  have hi := a.invertible_of_fusion k h u
  obtain ⟨χ,w,_⟩ := a.character hi
  exact ⟨I,a,χ,hi,w,a.module_formula k h u w⟩

end CatLib.Augmented
