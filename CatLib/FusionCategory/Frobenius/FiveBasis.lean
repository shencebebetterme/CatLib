/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:34:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveCancellation

/-! # Testing the pentagon on a basis modulo common differences -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w


section
variable [FiniteDimensional ℂ V] (S : Submodule ℂ V)

def testVector (j : Fin (Module.finrank ℂ (V ⧸ S))) : V :=
  (S.mkQ_surjective (Module.finBasis ℂ (V ⧸ S) j)).choose

theorem testVector_image (j : Fin (Module.finrank ℂ (V ⧸ S))) :
    S.mkQ (testVector S j) = Module.finBasis ℂ (V ⧸ S) j :=
  (S.mkQ_surjective (Module.finBasis ℂ (V ⧸ S) j)).choose_spec

theorem testVector_iff (U : Submodule ℂ V) (h : S ≤ U) :
    (∀ j, testVector S j ∈ U) ↔ ∀ v, v ∈ U := by
  refine ⟨fun hs v => ?_,fun hu j => hu _⟩
  have ht : ⊤ ≤ U.map S.mkQ := by
    rw [← (Module.finBasis ℂ (V ⧸ S)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_,hs j,testVector_image S j⟩
  obtain ⟨x,hx,he⟩ := ht (show S.mkQ v ∈ (⊤ : Submodule ℂ (V ⧸ S)) from Submodule.mem_top)
  have hd : v-x ∈ S := by
    rw [← S.ker_mkQ,LinearMap.mem_ker,map_sub,he,sub_self]
  exact (sub_add_cancel v x) ▸ U.add_mem (h hd) hx

end

variable (P Q R S T : Colored r w)

def BasisTest [FiniteDimensional ℂ V] : Prop :=
  ∀ j, testVector (commonDifferences σ P Q R S T) j ∈ checkSpace τ σ N b P Q R S T

theorem basisTest_iff [FiniteDimensional ℂ V] (hr : 0 < r) (hP : P^r = 1)
    (hQ : Q^r = 1) (hR : R^r = 1) (hS : S^r = 1) (hT : T^r = 1) :
    BasisTest τ σ N b P Q R S T ↔ ∀ z, z ∈ checkSpace τ σ N b P Q R S T :=
  testVector_iff _ _ (telescoping τ σ N b P Q R S T hr hP hQ hR hS hT)

end CatLib.Frobenius.Disk
