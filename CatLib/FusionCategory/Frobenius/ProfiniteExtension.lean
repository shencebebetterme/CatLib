/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:32:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompactMatrices
public import CatLib.FusionCategory.Frobenius.PlaceCoordinates
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-! # Extending monodromy to the profinite completion

Trace bounds at a p-adic place suffice for a semisimple representation.
The version assuming bounds on the entries also works for infinitesimal
deformations, whose middle terms need not be semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module ProfiniteGrp

set_option backward.isDefEq.respectTransparency false

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {p : ℕ} [Fact p.Prime]

abbrev completion (G : Type) [Group G] : ProfiniteGrp :=
  ProfiniteCompletion.completion (GrpCat.of G)

def incl (G : Type) [Group G] : G →* completion G :=
  (ProfiniteCompletion.eta (GrpCat.of G)).hom

theorem incl_dense (G : Type) [Group G] : DenseRange (incl G) :=
  ProfiniteCompletion.denseRange (GrpCat.of G)

theorem extend_compact {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (f : G →* P) :
    ∃ F : completion G →ₜ* P, ∀ g, F (incl G g) = f g := by
  let t := ProfiniteCompletion.lift (G := GrpCat.of G) (P := ProfiniteGrp.of P) (GrpCat.ofHom f)
  refine ⟨t.hom,fun g => ?_⟩
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom
    (ProfiniteCompletion.lift_eta (G := GrpCat.of G) (P := ProfiniteGrp.of P)
      (GrpCat.ofHom f))) g

variable [Fintype I] [DecidableEq I]
local notation "K" => PadicAlgCl p
local notation "M" => Matrix I I K

theorem extend_matrix [Group.FG G] (f : G →* M)
    (b : ∀ i j, ∃ C : ℝ, ∀ g, ‖f g i j‖ ≤ C) :
    ∃ F : completion G →* M, Continuous F ∧ ∀ g, F (incl G g) = f g := by
  let H := f.toHomUnits.range.topologicalClosure
  have : TotallyDisconnectedSpace Mˣ := disconnected_matrices
  have : CompactSpace H := compact_matrix_closure f b
  let u : G →* H := f.toHomUnits.codRestrict H fun g =>
    f.toHomUnits.range.le_topologicalClosure ⟨g,rfl⟩
  obtain ⟨F,hF⟩ := extend_compact u
  exact ⟨(Units.coeHom M).comp (H.subtype.comp F.toMonoidHom),
    Units.continuous_val.comp (continuous_subtype_val.comp F.continuous),
    fun g => congrArg (fun a : H => (a.val : M)) (hF g)⟩

def entry (B : Basis I ℂ V) (ij : I × I) : Dual ℂ (End ℂ V) :=
  (B.coord ij.1).comp (LinearMap.applyₗ (R := ℂ) (B ij.2))

theorem entry_separates (B : Basis I ℂ V) (z : End ℂ V)
    (h : ∀ ij, entry B ij z = 0) : z = 0 := by
  apply (LinearMap.toMatrixAlgEquiv B).injective
  rw [map_zero]
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrixAlgEquiv_apply,Matrix.zero_apply]
  exact h (i,j)

variable [FiniteDimensional ℂ V]

theorem extend_bounded [Group.FG G] (κ : ℂ ≃+* K) (σ : Representation ℂ G V)
    (b : PlaceBounded κ.toRingHom σ) :
    ∃ τ : Representation ℂ (completion G) V, ContinuousAtPlace κ.toRingHom τ ∧
      pull τ (incl G) = σ := by
  let B := Module.finBasis ℂ V
  let e : End ℂ V ≃+* Matrix _ _ K := (LinearMap.toMatrixAlgEquiv B).toRingEquiv.trans κ.mapMatrix
  have ent (T : End ℂ V) (i j) : e T i j = κ (entry B (i,j) T) := by
    change κ (LinearMap.toMatrixAlgEquiv B T i j) = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    rfl
  let f := e.toMonoidHom.comp σ
  have hb (i j) : ∃ C : ℝ, ∀ g, ‖f g i j‖ ≤ C := by
    obtain ⟨C,hC⟩ := b (entry B (i,j))
    refine ⟨C,fun g => ?_⟩
    change ‖e (σ g) i j‖ ≤ C
    rw [ent]
    exact hC g
  obtain ⟨F,c,hF⟩ := extend_matrix f hb
  let τ : Representation ℂ (completion G) V := e.symm.toMonoidHom.comp F
  refine ⟨τ,?_,MonoidHom.ext fun g => ?_⟩
  · apply PlaceContinuous.of_tests (entry B) (entry_separates B)
    rintro ⟨i,j⟩
    have eq : (fun x => κ (entry B (i,j) (τ x))) = fun x => F x i j := by
      funext x
      rw [← ent]
      change e (e.symm (F x)) i j = _
      rw [e.apply_symm_apply]
    change Continuous fun x => κ (entry B (i,j) (τ x))
    rw [eq]
    exact c.matrix_elem i j
  change e.symm (F (incl G g)) = σ g
  rw [hF]
  exact e.symm_apply_apply _

theorem extend_of_trace [Group.FG G] (κ : ℂ ≃+* K) (σ : Representation ℂ G V)
    [σ.IsSemisimpleRepresentation] (h : ∃ C : ℝ, ∀ g, ‖κ (character σ g)‖ ≤ C) :
    ∃ τ : Representation ℂ (completion G) V, ContinuousAtPlace κ.toRingHom τ ∧
      pull τ (incl G) = σ :=
  extend_bounded κ σ (bounded_of_trace σ h)

end CatLib.Frobenius.External.Companion
