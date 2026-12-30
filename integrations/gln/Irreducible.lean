/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:23:32 +08:00
-/
import CatLib.FusionCategory.Frobenius.AdicIrreducible
import integrations.gln.Density

/-! # A single curve suffices for geometric irreducibility

Use the full matrix span of the companion on a curve, and then the
procyclic quotient of the ambient arithmetic group. This avoids
using a trace formula for the top weight.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Module Set

variable {G B V : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {π τ : Representation ℂ A.Total V} {D : Set A.Total}

theorem TestCurve.irreducible (lc : LC) (C : TestCurve D p ℓ) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom π) (ir : π.IsIrreducible) (det : determinantFinite π)
    (t : PlaceContinuous ι.toRingHom τ)
    (poly : ∀ x ∈ D, (π x).charpoly = (τ x).charpoly) : τ.IsIrreducible := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A.Total) π.asModule
  let σ : Gal C.K p (finrank ℂ V) :=
    ⟨adicMatrices κ (pull π C.map),adicMatrices.cont (κ := κ)
      (ρ := pull π C.map) (c.comp C.cont), A.curve_coefficients d c C.map⟩
  have un (v : P C.k C.K) (hv : v ∉ C.omitPlaces) : σ.Unr v :=
    fun w hw g hg => (places C.k C.K).unramified_matrices (C.unramified v hv) κ π g
      ⟨w,hw,hg⟩
  have o : σ.IsIrreducibleFiniteOrderDet C.k := by
    refine ⟨finrank_pos (R := ℂ) (M := V),?_,
      adicMatrices.span κ (irreducible_pull_dense c C.onto.denseRange ir),
      adicMatrices.det_order κ (det.pull C.map)⟩
    apply (C.few.image (fun v => v.1)).subset
    rintro _ ⟨v,rfl,hv⟩
    exact ⟨v,Classical.byContradiction fun z => hv (un v z),rfl⟩
  obtain ⟨N,a,_,l⟩ := companion_of_LC lc C.global C.hp C.hl σ o (κ.symm.trans ι).toRingHom
  obtain ⟨η,u,h⟩ := representation_of_matrices (V := V) ι N.ρ N.cont
  have span : (adicMatrices ι η) = N.ρ :=
    MonoidHom.ext fun g => Units.ext (h g)
  have irr : η.IsIrreducible :=
    adicMatrices.irreducible ι (by rw [span]; exact a.2.2.1)
  apply irreducible_of_pull C.map
  apply irreducible_on_tests C.dense u irr (t.comp C.cont)
  rintro _ ⟨v,hv,_,⟨w,hw,g,hg,rfl⟩,m,_,rfl⟩
  obtain ⟨Z,hZ,ht,_⟩ := l v (un v hv)
  have eq := ht.2 w hw g hg
  rw [← h,← hZ.2 w hw g hg] at eq
  have pp := matrixPlace.compare_roots κ ι (π (C.map g⁻¹)) (η g⁻¹) eq
  change character η ((g⁻¹) ^ m) = character τ (C.map ((g⁻¹) ^ m))
  rw [character,character,map_pow C.map,map_pow η,map_pow τ]
  exact powers_of_charpoly (pp.symm.trans (poly _ (C.images v hv _ ⟨w,hw,g,hg,rfl⟩))) m

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem TestCurve.dense_target (C : TestCurve D p ℓ)
    (pow : ∀ a ∈ D, ∀ n : ℕ, 0 < n → a^n ∈ D) : Dense D :=
  (C.onto.denseRange.dense_image C.cont C.dense).mono
    (mapsTo_iff_image_subset.mp (C.test pow))

theorem TestCurve.geometric [IsTopologicalGroup B] (lc : LC) (C : TestCurve D p ℓ)
    (pow : ∀ a ∈ D, ∀ n : ℕ, 0 < n → a^n ∈ D) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom π) (ir : (pull π A.embed).IsIrreducible)
    (det : determinantFinite π) (t : PlaceContinuous ι.toRingHom τ)
    (poly : ∀ x ∈ D, (π x).charpoly = (τ x).charpoly) :
    (pull τ A.embed).IsIrreducible :=
  ArithmeticAction.geometric_irreducible (C.dense_target pow) c ir t
    (C.irreducible lc d c (irreducible_of_pull _ ir) det t poly)
    (fun x hx => character_of_charpoly (poly x hx))

end CatLib.Frobenius.Gln
