/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:24:54 +08:00
-/
module

public import CatLib.FusionRing.MatrixModel

/-! # Matrix models over an intermediate field

If each coefficient belongs to K, the action restricts to a unital ring
homomorphism into matrices over K. Entrywise scalar extension recovers
the original action in the chosen basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A] {L : Type*} [Field L] [CharZero L]
    {V : Type*} [AddCommGroup V] [Module L V]
    {I : Type*} [Fintype I] [DecidableEq I]

theorem restrict_matrices (ρ : A →+* End L V) (b : Basis I L V) (K : IntermediateField ℚ L)
    (coeff : ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ K) :
    ∃ M : A →+* Matrix I I K,
      ∀ a, (algebraMap K L).mapMatrix (M a) = LinearMap.toMatrix b b (ρ a) := by
  let N := (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp ρ
  let φ : Matrix I I K →+* Matrix I I L := (algebraMap K L).mapMatrix
  have inj : Function.Injective φ := fun _ _ h => Matrix.ext fun i j =>
    (algebraMap K L).injective (congrFun (congrFun h i) j)
  let F (a : A) : Matrix I I K := Matrix.of fun i j => ⟨N a i j, coeff a i j⟩
  have ext (a) : φ (F a) = N a := rfl
  let M : A →+* Matrix I I K :=
    { toFun := F
      map_one' := inj (by rw [ext, map_one, map_one])
      map_zero' := inj (by rw [ext, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [ext, map_add N, map_add φ, ext, ext])
      map_mul' := fun a b => inj (by rw [ext, map_mul N, map_mul φ, ext, ext]) }
  exact ⟨M, ext⟩

end CatLib.ActionSpan
