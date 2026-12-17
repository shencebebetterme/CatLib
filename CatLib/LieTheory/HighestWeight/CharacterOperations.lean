/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.VermaModule
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.DirectSum.Finite

@[expose] public section

namespace CatLib.LieTheory

open scoped DirectSum

variable {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H]
variable {P : Type*} [AddCommGroup P]

/-- For a one-dimensional trivial representation `V`, only the zero weight
occurs. Its coefficient is one in the character indexed by `ev`. -/
theorem formalCharacter_trivial [LieRing.IsNilpotent H] (V : Type*) [AddCommGroup V]
    [Module K V] [LieRingModule H V] [LieModule K H V] [LieModule.IsTrivial H V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 1)
    (ev : P →+ (H → K)) (hinj : Function.Injective ev) :
    formalCharacter V ev hinj = 1 := by
  classical
  ext μ
  rw [formalCharacter_coeff]
  by_cases hμ : μ = 0
  · subst μ
    have hspace : LieModule.weightSpace V (ev 0) = ⊤ := by
      ext v
      simp [LieModule.mem_weightSpace, trivial_lie_zero]
    rw [hspace]
    change (Module.finrank K (⊤ : Submodule K V) : ℤ) = _
    simp [hdim]
  · have hne : ev μ ≠ 0 := fun h => hμ (hinj (h.trans ev.map_zero.symm))
    obtain ⟨x, hx⟩ : ∃ x : H, ev μ x ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have vanish (v : LieModule.weightSpace V (ev μ)) : (v : V) = 0 := by
      have hv := (LieModule.mem_weightSpace _ _).mp v.property x
      rw [trivial_lie_zero] at hv
      exact (smul_eq_zero.mp hv.symm).resolve_left hx
    have : Subsingleton (LieModule.weightSpace V (ev μ)) :=
      ⟨fun a b => Subtype.ext ((vanish a).trans (vanish b).symm)⟩
    simp [Module.finrank_zero_of_subsingleton, AddMonoidAlgebra.one_def, Ne.symm hμ]

section DirectSum

variable {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, LieRingModule H (V i)] [∀ i, LieModule K H (V i)]

/-- The `χ`-weight vectors in a finite direct sum of `V i` are exactly the
tuples whose `i`th component is a `χ`-weight vector in `V i`. -/
noncomputable def weightSpaceDirectSumEquiv (χ : H → K) :
    LieModule.weightSpace (⨁ i, V i) χ ≃ₗ[K] ∀ i, LieModule.weightSpace (V i) χ := by
  classical
  let components : LieModule.weightSpace (⨁ i, V i) χ →ₗ[K] ∀ i, LieModule.weightSpace (V i) χ := {
    toFun v i := ⟨v.val i, (LieModule.mem_weightSpace _ _).mpr fun x =>
      congrArg (fun z : ⨁ i, V i => z i) ((LieModule.mem_weightSpace _ _).mp v.property x)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine LinearEquiv.ofBijective components ⟨?_, ?_⟩
  · intro v w h
    exact Subtype.ext (DFinsupp.ext fun i => congrArg Subtype.val (congrFun h i))
  · intro w
    let v : ⨁ i, V i := DFinsupp.equivFunOnFintype.symm (fun i => (w i).val)
    have hv : v ∈ LieModule.weightSpace (⨁ i, V i) χ := by
      apply (LieModule.mem_weightSpace (M := ⨁ i, V i) χ v).mpr
      intro x
      exact DFinsupp.ext fun i => (LieModule.mem_weightSpace _ _).mp (w i).property x
    exact ⟨⟨v, hv⟩, rfl⟩

/-- The formal character of the finite direct sum of `V i` is the sum of
their characters. Taking dimensions of the componentwise weight spaces
gives equality of the coefficient at every lattice weight. -/
theorem formalCharacter_directSum [LieRing.IsNilpotent H] [∀ i, FiniteDimensional K (V i)]
    (ev : P →+ (H → K)) (hinj : Function.Injective ev) :
    formalCharacter (⨁ i, V i) ev hinj = ∑ i, formalCharacter (V i) ev hinj := by
  classical
  ext μ
  simp only [formalCharacter_coeff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [(weightSpaceDirectSumEquiv V (ev μ)).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]

end DirectSum

end CatLib.LieTheory
