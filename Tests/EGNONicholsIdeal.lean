import CatLib.HopfAlgebra.YetterDrinfeld.NicholsIdeal

open CatLib.YetterDrinfeld
open scoped TensorProduct

variable (k K V : Type*) [Field k] [AddCommGroup K] [Module k K]
    [AddCommGroup V] [Module k V]
local notation "T" => TensorAlgebra k V
local notation "pieces" => (fun n : ℕ => LinearMap.range (TensorAlgebra.ι k : V →ₗ[k] T) ^ n)

example [CoalgebraStruct k T] (S : Module.End k T) (ρ : K → Module.End k T)
    (δ : T →ₗ[k] K ⊗[k] T) :
    ∃ I : Submodule k T, IsGradedHopfIdeal (GradedAlgebra.proj pieces) S ρ δ I ∧
      I ≤ tensorDegreesGeTwo k V ∧ ∀ J, IsGradedHopfIdeal (GradedAlgebra.proj pieces) S ρ δ J →
        J ≤ tensorDegreesGeTwo k V → J ≤ I := by
  obtain ⟨I, h, hi⟩ := exists_largest_tensorHopfIdeal k V S ρ δ
  exact ⟨I, h.1, h.2, fun J hJ hbound => hi ⟨hJ,hbound⟩⟩

#print axioms IsGradedHopfIdeal.iSup
#print axioms IsGradedHopfIdeal.largest_isGreatest
#print axioms exists_largest_tensorHopfIdeal

