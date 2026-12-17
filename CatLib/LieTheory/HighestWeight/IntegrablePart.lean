/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:05:36 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.VermaModule
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Integrable vectors for a family of Lie subalgebras

The adjoint action contributes just one finite-dimensional tensor factor.
Consequently the vectors locally finite under a fixed subalgebra are
stable under the full ambient Lie algebra, even if the subalgebra is
not an ideal.
-/

@[expose] public section
namespace CatLib.LieTheory
open scoped TensorProduct

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- The span of all `⁅x,v⁆` for `x ∈ L`, `v ∈ N` is stable under the
subalgebra `H` preserving `N`. -/
private theorem finite_action_space [FiniteDimensional K L] (H : LieSubalgebra K L)
    (N : LieSubmodule K H V) [FiniteDimensional K N] :
    ∃ P : LieSubmodule K H V, FiniteDimensional K P ∧
      ∀ x : L, ∀ v ∈ N, ⁅x,v⁆ ∈ P := by
  let F : L ⊗[K] N →ₗ[K] V := (LieModule.toModuleHom K L V).toLinearMap.comp
    (TensorProduct.map LinearMap.id N.toSubmodule.subtype)
  have act (x : L) (v : N) : F (x ⊗ₜ[K] v) = ⁅x,(v : V)⁆ := by
    simp [F]
    rfl
  have mem (x : L) (v : N) : ⁅x,(v : V)⁆ ∈ F.range := ⟨_, act x v⟩
  let P : LieSubmodule K H V :=
    { toSubmodule := F.range
      lie_mem := by
        rintro x _ ⟨t, rfl⟩
        induction t using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [map_add, lie_add]
          exact F.range.add_mem ha hb
        | tmul y w =>
          rw [act]
          change ⁅(x : L), ⁅y,(w : V)⁆⁆ ∈ F.range
          rw [leibniz_lie]
          exact F.range.add_mem (mem _ w) (mem y ⁅x,w⁆) }
  exact ⟨P, inferInstanceAs (Module.Finite K F.range), fun x v hv => mem x ⟨v, hv⟩⟩

variable {ι : Type*} [FiniteDimensional K L] (S : ι → LieSubalgebra K L)

/-- Vectors locally finite for each `S i`, as a submodule for all of `L`.
In Kirillov 8.57, `S` consists of the simple-root copies of sl₂. -/
def integrablePart (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] : LieSubmodule K L V where
  carrier := {v | ∀ i, ∃ N : LieSubmodule K (S i) V, FiniteDimensional K N ∧ v ∈ N}
  zero_mem' i := by
    refine ⟨⊥, ?_, LieSubmodule.zero_mem _⟩
    change Module.Finite K (⊥ : LieSubmodule K (S i) V).toSubmodule
    rw [LieSubmodule.bot_toSubmodule]
    infer_instance
  add_mem' {v w} hv hw i := by
    obtain ⟨N, hn, hv⟩ := hv i
    obtain ⟨P, hp, hw⟩ := hw i
    refine ⟨N ⊔ P, ?_, (LieSubmodule.mem_sup _ _ _).mpr ⟨v, hv, w, hw, rfl⟩⟩
    change Module.Finite K (N ⊔ P).toSubmodule
    rw [LieSubmodule.sup_toSubmodule]
    infer_instance
  smul_mem' c v hv i := by
    obtain ⟨N, hn, h⟩ := hv i
    exact ⟨N, hn, N.smul_mem c h⟩
  lie_mem {x v} hv i := by
    obtain ⟨N, hn, h⟩ := hv i
    obtain ⟨P, hp, mem⟩ := finite_action_space (S i) N
    exact ⟨P, hp, mem x v h⟩

/-- Membership means precisely that each individual cyclic submodule
under a member of the family is finite-dimensional. -/
theorem mem_integrablePart (v : V) : v ∈ integrablePart S V ↔
    ∀ i, FiniteDimensional K (LieSubmodule.lieSpan K (S i) {v}) := by
  constructor
  · intro hv i
    obtain ⟨N, hn, h⟩ := hv i
    have le : LieSubmodule.lieSpan K (S i) {v} ≤ N :=
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr h)
    exact Module.Finite.of_injective (LieSubmodule.inclusion le).toLinearMap
      (LieSubmodule.inclusion_injective le)
  · exact fun h i => ⟨_, h i, LieSubmodule.subset_lieSpan rfl⟩

/-- Kirillov 8.57. The submodule of integrable vectors is itself integrable. -/
theorem isIntegrableFor_integrablePart : IsIntegrableFor S (integrablePart S V) := by
  intro v i
  let A := integrablePart S V
  let N := LieSubmodule.lieSpan K (S i) {(v : V)}
  have : FiniteDimensional K N := (mem_integrablePart S (v : V)).mp v.property i
  let U := LieSubmodule.lieSpan K (S i) {v}
  have le : U ≤ N.comap (A.incl.restrictLie (S i)) :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      (show (v : V) ∈ N from LieSubmodule.subset_lieSpan rfl))
  let f : U →ₗ[K] N := (A.toSubmodule.subtype.comp U.toSubmodule.subtype).codRestrict
    N.toSubmodule (fun u => le u.property)
  exact Module.Finite.of_injective f (fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : N => (z : V)) e)))

end CatLib.LieTheory
