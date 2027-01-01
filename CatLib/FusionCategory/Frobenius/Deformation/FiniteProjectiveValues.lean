/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:54:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SeparatedValues

/-! # Recover finite geometric monodromy from finitely many projective traces
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Polynomial
variable {K V G : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] {ρ : Representation K G V}

theorem finite_of_projective (s : ρ.IsIrreducible) (n : 0 < finrank K V)
    (b : (range (LinearMap.det.comp ρ)).Finite)
    (t : (range fun g => projectiveTrace (ρ.toHomUnits g)).Finite) :
    (range ρ).Finite := by
  apply finite_of_traces s
  let roots (a : K) := (X^finrank K V - C a).roots.toFinset
  apply ((t.image2 (· * ·) b).biUnion (t := fun a => (roots a : Set K))
    (fun _ _ => Finset.finite_toSet _)).subset
  rintro _ ⟨g,rfl⟩
  let T := ρ.toHomUnits g
  refine mem_iUnion₂.mpr ⟨_,⟨_,mem_range_self g,_,mem_range_self g,rfl⟩,?_⟩
  change _ ∈ (X^finrank K V - C (projectiveTrace T * LinearMap.det T.val)).roots.toFinset
  rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero n _),IsRoot.def,
    eval_sub,eval_pow,eval_X,eval_C,projectiveTrace,mul_assoc,← map_mul,
    Units.inv_mul,map_one,mul_one]
  exact sub_self _

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) K]

theorem integral_of_finite (n : 0 < finrank K V) (h : (range ρ).Finite) (g : G) :
    IsIntegral (ZMod ℓ) (LinearMap.trace K V (ρ g)) := by
  let b := finBasis K V
  have : Nonempty (Fin (finrank K V)) := ⟨⟨0,n⟩⟩
  let f := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  have m : (range f).Finite := (h.image (LinearMap.toMatrixAlgEquiv b)).subset
    (range_subset_iff.mpr fun x => ⟨_,mem_range_self x,rfl⟩)
  rw [LinearMap.trace_eq_matrix_trace K b]
  exact trace_torsion (torsion_of_finite m g)

end CatLib.Frobenius.Deformation
