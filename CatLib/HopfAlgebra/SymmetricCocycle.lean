/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:09:33 +08:00
-/
module

public import CatLib.HopfAlgebra.SymmetricCocycleSpectrum

/-! # Symmetric two-cocycles are coboundaries (EGNO Lemma 5.10.3)

The quotient modulo coboundaries carries the doubling operator. A symmetric
cocycle represents a class with eigenvalue two, but the class is also a sum
of eigenvectors with different eigenvalues. Independence gives vanishing.
-/

@[expose] public section
namespace SymmetricAlgebra

open Coalgebra Module.End
open scoped TensorProduct

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- If a class in an invariant quotient is an eigenvector of eigenvalue `r`
and its representative is spanned by eigenspaces with other eigenvalues,
the class vanishes. -/
private theorem mem_of_other_eigenspaces (f : Module.End k M) (W : Submodule k M)
    (hW : W ≤ W.comap f) (r : k) (u : M) (he : f u - r • u ∈ W)
    (hu : u ∈ ⨆ c ∈ {c : k | c ≠ r}, eigenspace f c) : u ∈ W := by
  let g := W.mapQ W f hW
  have h₁ : W.mkQ u ∈ eigenspace g r := by
    rw [mem_eigenspace_iff]
    change W.mkQ (f u) = r • W.mkQ u
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact Submodule.Quotient.mk_eq_zero W |>.mpr he
  let E := ⨆ c ∈ {c : k | c ≠ r}, eigenspace g c
  have h₂ : (⨆ c ∈ {c : k | c ≠ r}, eigenspace f c) ≤ E.comap W.mkQ := by
    refine iSup_le fun c => iSup_le fun hc => ?_
    intro v hv
    have hv' : W.mkQ v ∈ eigenspace g c := by
      rw [mem_eigenspace_iff]
      change W.mkQ (f v) = c • W.mkQ v
      rw [mem_eigenspace_iff.mp hv, map_smul]
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc hv')
  have hd : Disjoint (eigenspace g r) E :=
    (eigenspaces_iSupIndep g).disjoint_biSup (show r ∉ {c : k | c ≠ r} from fun h => h rfl)
  exact (Submodule.Quotient.mk_eq_zero W).mp (Submodule.disjoint_def.mp hd _ h₁ (h₂ hu))

open Cocycle

variable (k V : Type*) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
local notation "S" => SymmetricAlgebra k V

/-- EGNO Lemma 5.10.3. A symmetric tensor satisfying (5.18) in the symmetric
algebra is a reduced coproduct. The vector space may be infinite-dimensional. -/
theorem exists_coboundary_of_symmetric_cocycle (u : S ⊗[k] S)
    (hs : TensorProduct.comm k S S u = u)
    (hcoc : TensorProduct.assoc k S S S ((comul (R := k)).rTensor S u + u ⊗ₜ[k] (1 : S)) =
      (comul (R := k)).lTensor S u + (1 : S) ⊗ₜ[k] u) :
    ∃ w : S, u = comul (R := k) w - w ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] w := by
  let W := LinearMap.range (coboundary k V)
  have hW : W ≤ W.comap (double k V).toLinearMap := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (double_coboundary k V a).symm⟩
  have hu : u ∈ W := mem_of_other_eigenspaces _ W hW 2 u
    ⟨_, (double_sub_two k V hs hcoc).symm⟩ (mem_iSup_eigenspace_ne_two k V hcoc)
  obtain ⟨w, hw⟩ := hu
  exact ⟨w, hw.symm⟩

end SymmetricAlgebra
