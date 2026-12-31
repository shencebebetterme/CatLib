/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:17:45 +08:00
-/
import integrations.gln.BoundaryWeights
import integrations.gln.CurvePure
import AnabelianGeometry.Foundations.GaloisRepresentations.FiniteDeterminantTwist.Main

/-! # Keeping the normalization of a single simple local system

The argument adapts the chart construction in
AnabelianGeometry/Foundations/GaloisRepresentations/FiniteDeterminantTwist/Degree.lean
from constantterm/gln (Apache 2.0, see LICENSES/gln). Use the entire
irreducible system in the chart, so the comparison is an equality of
matrices on inertia as well as at good points.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open LocalSystemEquidistribution SimpleSystemsOnChart GeometricEquivalenceCharacter
open CommonElement
open SystemDescentIntertwiner ArtinSchreierMonodromy DegreeCharacterDensity

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {ℓ r : ℕ} [Fact ℓ.Prime]

theorem normalize_simple (hK : B.IsFunField ka K) (hl : (ℓ : ka) ≠ 0)
    (Z : ValuationSubringSet K) (few : Z.Finite) (cut : ∃ v ∈ Z, v ≠ ⊤)
    (σ : Gal K ℓ r) (off : ∀ g ∈ InertiaOff₂ Z, σ.ρ g = 1)
    (pos : 1 ≤ r)
    (span : Submodule.span (PadicAlgCl ℓ) (Set.range fun g => (σ.ρ g).val) = ⊤) :
    ∃ (T : Gal K ℓ r) (z : PadicAlgCl ℓ), ‖z‖ = 1 ∧
      IsOfFinOrder (Matrix.GeneralLinearGroup.det.comp T.ρ) ∧
      Submodule.span (PadicAlgCl ℓ) (Set.range fun g => (T.ρ g).val) = ⊤ ∧
      ∀ (g : GK K) (n : ℕ), ActsAsPowerOnRootsOfUnity (Nat.card ka ^ n) g →
        (σ.ρ g⁻¹).val = z^n • (T.ρ g⁻¹).val := by
  obtain ⟨C,h⟩ := hCh_holds ka K Z hK few cut
  have := Fact.mk h.1
  have := Fintype.ofFinite ka
  have : CharP ka C.p := charP_of_card_eq_prime_pow (f := C.f)
    (by rw [← h.2.1,Nat.card_eq_fintype_card])
  have lp : ℓ ≠ C.p := fun e => hl (by rw [e]; exact CharP.cast_eq_zero _ _)
  let R : Sys C ℓ Z :=
    ⟨1,r,le_rfl,σ.ρ.comp (ConstantExtensionFixingSubgroup C 1).subtype,
      fun i j => (σ.cont.matrix_elem i j).comp continuous_subtype_val,
      σ.fin.imp fun _ e => ⟨e.1, fun _ => e.2 _⟩,
      fun s hs n g hg => off g.val ⟨s,⟨hs,n⟩,hg⟩⟩
  obtain ⟨k,kb,D,_,_,_,_,_,_,i,_,a,_,b,-,-,geo,-,-,-,nice,-,un⟩ :=
    dic h pts_holds curveAsChartDictionary_holds lp (le_refl 1) Set.finite_empty
  obtain ⟨m,hm,det⟩ := GeometricDeterminant.geo_det rankOne_case_holds b nice
    (sy i R dvd_rfl) (un R dvd_rfl).1
  have md (g) (hg : g ∈ N C) : (σ.ρ g).val.det ^ m = 1 := by
    let t := (⟨g,mem_constantExtensionSubgroup_one h g⟩ : ConstantExtensionFixingSubgroup C 1)
    have e : (i (i.symm t)).val = g := congrArg Subtype.val (i.apply_symm_apply t)
    have eq := det (i.symm t) ((geo _).mpr (e.symm ▸ hg))
    change (σ.ρ (i (i.symm t)).val).val.det ^ m = 1 at eq
    rwa [e] at eq
  obtain ⟨T,z,nz,p,q,c⟩ := exists_twist_det_isOfFinOrder h pos σ hm md span
  refine ⟨T,z,nz,q,p,fun g n e => c _ _ (dg_of_forall_isOfFinOrder_eq_pow h.1 ?_)⟩
  rw [← h.2.1]
  exact e

end CatLib.Frobenius.Gln
