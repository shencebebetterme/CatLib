/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:57:46 +08:00
-/
module

public import CatLib.LieTheory.CasimirOperator
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Central elements detecting nontrivial irreducible Lie representations -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V]
  [Module K V] [LieRingModule L V] [LieModule K L V]

/-- An endomorphism commuting with an irreducible Lie action over an algebraically
closed field is scalar. Each of its eigenspaces is a Lie submodule. -/
theorem scalar_of_commute_lieAction [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    [LieModule.IsIrreducible K L V] (T : End K V) (hc : ∀ x, Commute (toEnd K L V x) T) :
    ∃ c : K, T = algebraMap K (End K V) c := by
  obtain ⟨c, hc'⟩ := T.exists_eigenvalue
  let E : LieSubmodule K L V :=
    { toSubmodule := T.eigenspace c
      lie_mem := by
        intro x v hv
        change v ∈ T.eigenspace c at hv
        change ⁅x, v⁆ ∈ T.eigenspace c
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        change T ((toEnd K L V x) v) = c • (toEnd K L V x) v
        rw [show T ((toEnd K L V x) v) = (toEnd K L V x) (T v) from
          DFunLike.congr_fun (hc x).eq.symm v, hv, map_smul] }
  have hne : E ≠ ⊥ := fun h => hc' ((LieSubmodule.toSubmodule_eq_bot E).mpr h)
  have ht := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left hne
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  exact (Module.End.mem_eigenspace_iff.mp (show v ∈ E from ht ▸ LieSubmodule.mem_top v))

/-- For a simple nontrivial representation, a central element of U(g) acts by a nonzero
scalar while its augmentation is zero, hence it acts by zero on the trivial module.
The construction lifts the Casimir of the complementary ideal to U(g). -/
theorem exists_detecting_central_element [CharZero K] [IsAlgClosed K] [FiniteDimensional K L]
    [IsSemisimple K L] [FiniteDimensional K V] [LieModule.IsIrreducible K L V]
    (hact : ¬ ∀ x : L, ∀ v : V, ⁅x, v⁆ = 0) :
    ∃ z ∈ Subring.center (UniversalEnvelopingAlgebra K L), ∃ c : K, c ≠ 0 ∧
      lift K (toEnd K L V) z = algebraMap K (End K V) c ∧
      lift K (0 : L →ₗ⁅K⁆ K) z = 0 := by
  classical
  have : Nontrivial V := by
    by_contra! sub
    exact hact fun x v => Subsingleton.elim _ _
  obtain ⟨I, hi, cover⟩ := exists_trace_complement K L V
  have : Nontrivial I := by
    by_contra! sub
    apply hact
    intro x v
    obtain ⟨y,hy⟩ := cover x
    rw [hy, Subsingleton.elim y 0, zero_lie]
  let F := lift K ((ι K (L := L)).comp I.incl)
  let C := casimirOfBasis (traceForm K I V) hi (finBasis K I)
  let z := F C
  have centerI := casimirOfBasis_mem_center _ hi (traceForm_lieInvariant K I V) (finBasis K I)
  have hz : z ∈ Subring.center (UniversalEnvelopingAlgebra K L) := by
    apply (enveloping_mem_center_iff K L _).mpr
    intro x
    let J := I.killingCompl
    have cp : IsCompl I J := I.isCompl_killingCompl
    obtain ⟨a,ha,b,hb,rfl⟩ := (LieSubmodule.mem_sup I J x).mp
      (by rw [cp.sup_eq_top]; exact LieSubmodule.mem_top x)
    rw [map_add, add_lie]
    have first : ⁅ι K a, z⁆ = 0 := by
      have h := (enveloping_mem_center_iff K I _).mp centerI (⟨a,ha⟩ : I)
      have e := congrArg F h
      simpa [F, z, C, Ring.lie_def, lift_ι_apply] using e
    have commute (y : I) : ⁅ι K b, ι K (y : L)⁆ = 0 := by
      rw [← LieHom.map_lie]
      have hb' : ⁅b, (y : L)⁆ ∈ J ⊓ I :=
        LieSubmodule.lie_le_inf J I (LieSubmodule.lie_mem_lie hb y.property)
      have eq : ⁅b, (y : L)⁆ = 0 := (LieSubmodule.mem_bot _).mp (cp.symm.inf_eq_bot ▸ hb')
      rw [eq, map_zero]
    rw [first, zero_add]
    have prod (u v : I) : ⁅ι K b, ι K (u : L) * ι K (v : L)⁆ = 0 := by
      have h1 : Commute (ι K b) (ι K (u : L)) := sub_eq_zero.mp (commute u)
      have h2 : Commute (ι K b) (ι K (v : L)) := sub_eq_zero.mp (commute v)
      exact sub_eq_zero.mpr (h1.mul_right h2).eq
    simp only [z, C, F, casimirOfBasis, map_sum, map_mul, lift_ι_apply, LieHom.comp_apply,
      lie_sum]
    exact Finset.sum_eq_zero fun i _ => prod _ _
  have ha : lift K (toEnd K L V) z = traceCasimir K I V hi := by
    simp [z, C, F, traceCasimir, casimirOfBasis]
    rfl
  have hcomm (x : L) : Commute (toEnd K L V x) (traceCasimir K I V hi) := by
    obtain ⟨y,hy⟩ := cover x
    rw [show toEnd K L V x = toEnd K I V y from LinearMap.ext hy]
    exact traceCasimir_commute K I V hi y
  obtain ⟨c,hc⟩ := scalar_of_commute_lieAction _ hcomm
  refine ⟨z,hz,c,?_,ha.trans hc,?_⟩
  · intro he
    rw [he, map_zero] at hc
    have h := trace_traceCasimir K I V hi
    rw [hc, map_zero] at h
    exact (Nat.cast_ne_zero.mpr (finrank_pos (R := K) (M := I)).ne') h.symm
  · simp [z, C, F, casimirOfBasis]

end CatLib.LieTheory
