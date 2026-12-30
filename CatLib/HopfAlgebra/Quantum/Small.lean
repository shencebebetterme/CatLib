/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:34:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerRoot
public import CatLib.HopfAlgebra.HopfSubalgebra
public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import CatLib.HopfAlgebra.Primitive.Ideal
import CatLib.HopfAlgebra.QuasiExponent.QuantumGroup
import CatLib.HopfAlgebra.SubalgebraFreeness

/-! # Small quantum groups in Lusztig's specialization

We use the image of the ordinary presentation in the divided-power
specialization. Quotienting the latter by the toral period relations
gives the reduced form. For period one the toral relations generate
exactly the two-sided ideal of the augmentation ideal of the image.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra HopfAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => Specialized D

/-- The ordinary generators inside the divided-power specialization. -/
def small : Subalgebra k S := (fromOrdinary D).range

theorem generator_mem_small (a : Generator ι) : generator D a ∈ small D :=
  ⟨gen D a, fromOrdinary_gen D a⟩

theorem dp_one_mem_small (s : Half) (i : ι) : dp D s i 1 ∈ small D := by
  cases s
  · exact generator_mem_small D (.E i)
  · exact generator_mem_small D (.F i)

theorem torus_mem_small (i : ι) : specialize D (torus D i) ∈ small D :=
  generator_mem_small D (.K i)

theorem torusInv_mem_small (i : ι) : specialize D (torusInv D i) ∈ small D :=
  generator_mem_small D (.Kinv i)

theorem dp_mem_small {l : ℕ} (odd : Odd l) (hl : 1 < l) (s : Half) (i : ι)
    (hp : IsPrimitiveRoot (D.param i) l) {r : ℕ} (hr : r < l) : dp D s i r ∈ small D := by
  have h := (small D).pow_mem (dp_one_mem_small D s i) r
  rw [ordinary_pow] at h
  have e := (small D).smul_mem h (quantumFactorial (D.param i) r)⁻¹
  rwa [inv_smul_smul₀ (quantumFactorial_ne_zero_of_lt_order hp odd hl hr)] at e

/-- The toral period relations, formed in the full Lusztig algebra. -/
def periodIdeal (n : ℕ) : TwoSidedIdeal S :=
  TwoSidedIdeal.span (Set.range fun i => specialize D (torus D i) ^ n - 1)

abbrev Reduced (n : ℕ) := S ⧸ (periodIdeal D n).asIdeal

variable [CharZero k]

theorem small_hopf : IsHopfSubalgebra (small D) :=
  isHopfSubalgebra_range k (fromOrdinaryBialgHom D)

theorem torus_groupLike (i : ι) : IsGroupLikeElem k (specialize D (torus D i)) := by
  have h := (isGroupLike_K D i).map (fromOrdinaryBialgHom D)
  rw [fromOrdinaryBialgHom_apply, K, fromOrdinary_gen] at h
  exact h

instance periodIdeal_hopf (n : ℕ) : Ideal.IsHopfIdeal k (periodIdeal D n).asIdeal := by
  apply skew_span_hopf
  rintro _ ⟨i,rfl⟩
  have hp : IsGroupLikeElem k (specialize D (torus D i) ^ n) :=
    ((⟨_,torus_groupLike D i⟩ : GroupLike k S) ^ n).isGroupLikeElem_val
  have one : IsGroupLikeElem k (1 : S) := IsGroupLikeElem.one
  refine ⟨specialize D (torus D i) ^ n,1,one,?_,?_⟩
  · rw [map_sub, hp.counit_eq_one, one.counit_eq_one, sub_self]
  · rw [map_sub, hp.comul_eq_tmul_self, one.comul_eq_tmul_self, tmul_sub, sub_tmul]
    abel

/-- Change the toral period by a Hopf quotient. -/
def reduce (n : ℕ) : S →ₐc[k] Reduced D n :=
  Bialgebra.Quotient.mkBialgHom (periodIdeal D n).asIdeal

theorem reduce_surjective (n : ℕ) : Function.Surjective (reduce D n) :=
  Ideal.Quotient.mk_surjective

theorem reduce_eq_zero (n : ℕ) (x : S) :
    reduce D n x = 0 ↔ x ∈ periodIdeal D n :=
  Ideal.Quotient.eq_zero_iff_mem

theorem reduce_torus_pow (n : ℕ) (i : ι) :
    reduce D n (specialize D (torus D i)) ^ n = 1 := by
  rw [← map_pow, ← map_one (reduce D n), ← sub_eq_zero, ← map_sub, reduce_eq_zero]
  exact TwoSidedIdeal.subset_span ⟨i,rfl⟩

/-- The reduced small quantum group is defined inside the reduced form. -/
def reducedSmall (n : ℕ) : Subalgebra k (Reduced D n) :=
  (small D).map (reduce D n).toAlgHom

theorem reducedSmall_hopf (n : ℕ) : IsHopfSubalgebra (reducedSmall D n) := by
  rw [reducedSmall, small, ← AlgHom.range_comp]
  exact isHopfSubalgebra_range k ((reduce D n).comp (fromOrdinaryBialgHom D))

@[simp] theorem reduce_one_torus (i : ι) :
    reduce D 1 (specialize D (torus D i)) = 1 := by
  simpa using reduce_torus_pow D 1 i

theorem reduce_one_small {x : S} (hx : x ∈ small D) :
    reduce D 1 x = algebraMap k (Reduced D 1) (counit (R := k) x) := by
  obtain ⟨y,rfl⟩ := hx
  let π := (reduce D 1).comp (fromOrdinaryBialgHom D)
  have hπ : ∀ i, π (K D i) = 1 := by
    intro i
    rw [BialgHom.comp_apply, fromOrdinaryBialgHom_apply, K, fromOrdinary_gen]
    exact reduce_one_torus D i
  have hw (i : ι) : D.w i i ≠ 1 := by
    rw [Datum.w, D.diag, weight_eq, zpow_ofNat, sq]
    intro e
    exact D.admissible i (eq_inv_of_mul_eq_one_left e)
  change π y = algebraMap k (Reduced D 1) (counit (R := k) (fromOrdinaryBialgHom D y))
  rw [CoalgHomClass.counit_comp_apply]
  exact AlgHom.congr_fun (trivial_of_toral π hπ hw) y

/-- Two equivalent descriptions of the kernel of the period-one map. -/
theorem periodIdeal_one :
    periodIdeal D 1 = TwoSidedIdeal.span {x : S | x ∈ small D ∧ counit (R := k) x = 0} := by
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [pow_one]
    exact TwoSidedIdeal.subset_span ⟨sub_mem (torus_mem_small D i) (one_mem _), by
      rw [map_sub, (torus_groupLike D i).counit_eq_one, Bialgebra.counit_one, sub_self]⟩
  · apply TwoSidedIdeal.span_le.mpr
    rintro x ⟨hx,hε⟩
    change x ∈ periodIdeal D 1
    rw [← reduce_eq_zero, reduce_one_small D hx, hε, map_zero]

end CatLib.QuantumGroup.Lusztig
