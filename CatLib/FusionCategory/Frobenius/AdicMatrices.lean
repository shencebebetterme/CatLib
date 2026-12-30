/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:32:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerCharacters
public import CatLib.FusionCategory.Frobenius.BoundedNormalizer

/-! # Comparing arithmetic monodromy with the matrix conventions in gln

Here the source is irreducible, in particular its operator span
is full. We check continuity and finite determinant in the coordinates
of GaloisSide.lean from constantterm/gln. All tests and the inverse
change of coordinates use the same basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Matrix

variable {G V L : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedField L] (κ : ℂ ≃+* L) (ρ : Representation ℂ G V)
local notation "I" => Fin (finrank ℂ V)

variable (V) in
def matrixPlace : End ℂ V ≃+* Matrix I I L :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toRingEquiv.trans κ.mapMatrix

def adicMatrices : G →* GL I L := ((matrixPlace V κ).toMonoidHom.comp ρ).toHomUnits

namespace matrixPlace

theorem coeff (T : End ℂ V) (i j : I) :
    matrixPlace V κ T i j = κ (entry (Module.finBasis ℂ V) (i,j) T) := by
  change κ (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) T i j) = _
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

theorem trace (T : End ℂ V) :
    (matrixPlace V κ T).trace = κ (LinearMap.trace ℂ V T) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V),Matrix.trace,
    Matrix.trace,map_sum]
  rfl

theorem det (T : End ℂ V) :
    (matrixPlace V κ T).det = κ (LinearMap.det T) := by
  rw [← LinearMap.det_toMatrix (Module.finBasis ℂ V)]
  exact (RingHom.map_det κ.toRingHom _).symm

theorem smul (a : ℂ) (T : End ℂ V) :
    matrixPlace V κ (a • T) = κ a • matrixPlace V κ T := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply,coeff,coeff,map_smul,smul_eq_mul,smul_eq_mul,map_mul]

theorem charpoly (T : End ℂ V) :
    (matrixPlace V κ T).charpoly = T.charpoly.map κ.toRingHom := by
  let b := Module.finBasis ℂ V
  change ((LinearMap.toMatrix b b T).map κ.toRingHom).charpoly = _
  rw [Matrix.charpoly_map,LinearMap.charpoly_toMatrix]

theorem compare_roots {L' : Type} [NormedField L'] (ι : ℂ ≃+* L') (T U : End ℂ V)
    (h : (matrixPlace V ι U).charpoly.roots =
      (matrixPlace V κ T).charpoly.roots.map (κ.symm.trans ι)) :
    T.charpoly = U.charpoly := by
  rw [charpoly,charpoly,(IsAlgClosed.splits U.charpoly).roots_map,
    (IsAlgClosed.splits T.charpoly).roots_map, Multiset.map_map] at h
  have e : (⇑(κ.symm.trans ι)) ∘ κ.toRingHom = ⇑ι.toRingHom := by
    funext x
    change ι (κ.symm (κ x)) = ι x
    rw [κ.symm_apply_apply]
  rw [e] at h
  have eq : T.charpoly.roots = U.charpoly.roots :=
    Multiset.map_injective ι.toRingHom.injective h.symm
  rw [(IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic,
    (IsAlgClosed.splits U.charpoly).eq_prod_roots_of_monic U.charpoly_monic,eq]

end matrixPlace

namespace adicMatrices

variable {κ ρ}

theorem cont [TopologicalSpace G] (h : PlaceContinuous κ.toRingHom ρ) :
    Continuous fun g => (adicMatrices κ ρ g).val := by
  apply continuous_matrix
  intro i j
  change Continuous (fun g => matrixPlace V κ (ρ g) i j)
  simp_rw [matrixPlace.coeff]
  exact h (entry _ _)

variable (κ) in
theorem span (h : ρ.IsIrreducible) :
    Submodule.span L (range fun g => (adicMatrices κ ρ g).val) = ⊤ := by
  apply top_unique
  intro T ht
  clear ht
  obtain ⟨X,rfl⟩ := (matrixPlace V κ).surjective T
  have mem : X ∈ Submodule.span ℂ (range ρ) := by rw [span_operators ρ h]; trivial
  induction mem using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨g,rfl⟩ := e
    exact Submodule.subset_span ⟨g,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r _ _ a => rw [matrixPlace.smul]; exact Submodule.smul_mem _ _ a

variable (κ) in
theorem det_order (h : determinantFinite ρ) :
    IsOfFinOrder (GeneralLinearGroup.det.comp (adicMatrices κ ρ)) := by
  let t := GeneralLinearGroup.det.comp (adicMatrices κ ρ)
  have f : Finite t.range := by
    have hr : (t.range : Set Lˣ).Finite := by
      apply Set.Finite.of_finite_image (f := Units.val) _ Units.val_injective.injOn
      apply (h.image κ).subset
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩,(matrixPlace.det κ (ρ x)).symm⟩
    exact hr.to_subtype
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨Nat.card t.range,Nat.card_pos,MonoidHom.ext fun g => ?_⟩
  change (t ^ Nat.card t.range) g = 1
  rw [MonoidHom.pow_apply]
  exact congrArg Subtype.val (pow_card_eq_one' (x := t.rangeRestrict g))

end adicMatrices

/-- Recover an action on V with the prescribed matrices. -/
theorem representation_of_matrices [TopologicalSpace G] (M : G →* GL I L)
    (c : Continuous fun g => (M g).val) :
    ∃ τ : Representation ℂ G V, PlaceContinuous κ.toRingHom τ ∧
      ∀ g, matrixPlace V κ (τ g) = (M g).val := by
  let τ : Representation ℂ G V :=
    (matrixPlace V κ).symm.toMonoidHom.comp ((Units.coeHom _).comp M)
  have e (g : G) : matrixPlace V κ (τ g) = (M g).val :=
    (matrixPlace V κ).apply_symm_apply _
  refine ⟨τ,?_,e⟩
  let b := Module.finBasis ℂ V
  apply PlaceContinuous.of_tests (entry b) (entry_separates b)
  rintro ⟨i,j⟩
  change Continuous fun g => κ (entry (Module.finBasis ℂ V) (i,j) (τ g))
  simp_rw [← matrixPlace.coeff,e]
  exact c.matrix_elem i j

end CatLib.Frobenius.External.Companion
