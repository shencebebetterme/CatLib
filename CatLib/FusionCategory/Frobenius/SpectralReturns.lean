/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:36:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteCharacterValues
public import CatLib.FusionCategory.Frobenius.RigidSummands

/-! # A spectral criterion for a finite Frobenius orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Constituent

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {S : Representation ℂ (completion G) W}

/-- Pointwise finiteness of the spectra on the discrete group. -/
def FiniteSpectra (α : completion G →ₜ* completion G)
    (R : Representation ℂ (completion G) V) : Prop :=
  ∀ g : G, {x : ℂ | ∃ i, End.HasEigenvalue (translate α R i g) x}.Finite

theorem FiniteSpectra.sub (h : FiniteSpectra α R) (L : W →ₗ[ℂ] V)
    (i : Injective L) (e : ∀ g v, L (S g v) = R g (L v)) : FiniteSpectra α S := by
  intro g
  refine (h g).subset ?_
  rintro z ⟨k,j⟩
  obtain ⟨x,u⟩ := j.exists_hasEigenvector
  refine ⟨k,End.hasEigenvalue_of_hasEigenvector (x := L x) ?_⟩
  rw [End.hasEigenvector_iff,End.mem_eigenspace_iff]
  refine ⟨?_,fun t => u.2 (i (t.trans (map_zero _).symm))⟩
  exact (e _ x).symm.trans ((congrArg L u.apply_eq_smul).trans (map_smul L z x))

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem Returns.characters (h : Returns α R) :
    (Set.range fun i => character (translate α R i)).Finite := by
  obtain ⟨k,p,U,⟨u,rfl⟩,e⟩ := h
  let X (i) := character (translate α R i)
  have d (i) : X (k+i) = X i := by
    funext g
    unfold X character
    rw [translate_apply,translate_apply,iterate_add_apply]
    let x := α^[i] (External.Companion.incl G g)
    have m : R (α^[k] x) = u.val * R x * u.inv := by
      rw [e,mul_assoc,u.val_inv,mul_one]
    rw [m,LinearMap.trace_mul_comm ℂ _ u.inv,← mul_assoc,u.inv_val,one_mul]
  have short (j) : ∃ i < k, X i = X j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j k with jk|kj
      · exact ⟨j,jk,rfl⟩
      obtain ⟨i,l,u⟩ := ih (j-k) (by omega)
      exact ⟨i,l,u.trans ((d _).symm.trans (congrArg X (Nat.add_sub_of_le kj)))⟩
  refine ((Set.finite_Iio k).image X).subset ?_
  rintro _ ⟨j,rfl⟩
  exact short j

theorem spectra_of_characters (h : (Set.range fun i => character (translate α R i)).Finite) :
    FiniteSpectra α R := by
  let I := Set.range fun i => character (translate α R i)
  have : Finite I := h.to_subtype
  choose j u using fun χ : I => χ.property
  intro g
  refine (Set.finite_iUnion fun χ : I => End.finite_hasEigenvalue (translate α R (j χ) g)).subset ?_
  rintro z ⟨i,p⟩
  let χ : I := ⟨character (translate α R i),Set.mem_range_self _⟩
  apply Set.mem_iUnion.mpr
  refine ⟨χ,?_⟩
  change End.HasEigenvalue (translate α R (j χ) g) z
  have l : character (translate α R (j χ)) = character (translate α R i) := u χ
  rw [End.hasEigenvalue_iff_isRoot_charpoly,charpoly_of_character l g]
  exact (End.hasEigenvalue_iff_isRoot_charpoly _ _).mp p

theorem Returns.spectra (h : Returns α R) : FiniteSpectra α R :=
  spectra_of_characters h.characters

variable [Group.FG G]

theorem FiniteSpectra.characters (h : FiniteSpectra α R) :
    (Set.range fun i => character (translate α R i)).Finite :=
  finite_of_values _ (fun g => finite_traces (fun i => translate α R i g) (h g)
    (fun i _ p => ⟨i,p⟩))

/-- Global semisimplicity is enough. Apply the spectral criterion to
each simple summand and combine the individual return times. -/
theorem FiniteSpectra.returns (h : FiniteSpectra α R) (s : R.IsSemisimpleRepresentation)
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α) : Returns α R := by
  apply returns_of_atoms s
  intro U i
  have f : FiniteSpectra α U.toRepresentation :=
    h.sub U.toSubmodule.subtype Subtype.val_injective (fun _ _ => rfl)
  obtain ⟨k,p,t⟩ := trace_return_of_finite (continuous_summand c s U) a f.characters
  exact covers_of_return s (simple_of_trace_return (irreducible_of_atom i) p t)

theorem returns_iff (s : R.IsSemisimpleRepresentation)
    (c : PlaceContinuous κ.toRingHom R) (a : Surjective α) :
    Returns α R ↔ ∀ g : G, (Set.range fun i => character (translate α R i) g).Finite := by
  refine ⟨fun h g => ?_,fun u =>
    (spectra_of_characters (finite_of_values _ u)).returns s c a⟩
  exact (h.characters.image fun χ => χ g).subset (by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Set.mem_range_self i,rfl⟩)

end Association

end CatLib.Frobenius.Growth
