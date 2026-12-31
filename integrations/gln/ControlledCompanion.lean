/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:39:28 +08:00
-/
import integrations.gln.CurvePunctures
import integrations.gln.PunctureLifts
import CatLib.FusionCategory.Frobenius.TraceNeighborhood

/-! # Curve companions with bounded traces and controlled inertia -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {F K V : Type} [Field F] [Finite F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {p ℓ r : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ (GK K) V} {S : Set (PadicAlgCl ℓ)}

omit [Fact p.Prime] [Fact ℓ.Prime] in
theorem ordinary_dense (global : B.IsFunField F K) {bad : Finset (P F K)} :
    Dense {g : GK K | ∃ v ∉ bad, g ∈ (places F K).frobenius v} := by
  have d : Dense {g : GK K | ∃ v ∉ bad, g⁻¹ ∈ (places F K).frobenius v} :=
    dense_setOf_of_forall_frobAt global (bad : Set _) bad.finite_toSet fun v hv w hw g hg =>
      ⟨v,hv,w,hw,g,hg,rfl⟩
  apply ((Homeomorph.inv (GK K)).surjective.denseRange.dense_image
    (Homeomorph.inv (GK K)).continuous d).mono
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem controlled_open (global : B.IsFunField F K)
    (hp : (p : F) ≠ 0) (hl : (ℓ : F) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ)
    (bad : Finset (P F K)) (un : ∀ v ∉ bad, ∀ g ∈ (places F K).inertia v, ρ g = 1)
    (cl : IsClosed S) (prop : ∀ v ∉ bad, ∀ g ∈ (places F K).frobenius v,
      PureAt ρ g ∧ UnitsAt ι.toRingHom ρ g ∧ ι (character ρ g) ∈ S) :
    ∃ τ : Representation ℂ (GK K) V, PlaceContinuous ι.toRingHom τ ∧
      (∀ g, ι (character τ g) ∈ S) ∧
      OpenPure bad ρ ∧ OpenPure bad τ ∧
      (∀ v ∉ bad, ∀ g ∈ (places F K).frobenius v, (ρ g).charpoly = (τ g).charpoly) ∧
      ∀ v : P F K, (∀ i ∈ (places F K).inertia v, ρ i = 1) →
        (∀ i ∈ (places F K).inertia v, τ i = 1) ∧
        ∀ g ∈ (places F K).frobenius v, (ρ g).charpoly = (τ g).charpoly := by
  have dense := ordinary_dense global (bad := bad)
  obtain ⟨x,v,hv,hx⟩ := dense.nonempty
  obtain ⟨τ,d,m⟩ := good_companion curveTheorems.langlands curveTheorems.tensor global hp hl
    c bad.finite_toSet un hx (ι := ι) (prop v hv x hx).2.1
  have src : OpenPure bad ρ := ⟨un,fun v u g h => (prop v u g h).1⟩
  have agree := fun v u => (m v (un v u)).2
  have dst : OpenPure bad τ := by
    refine ⟨fun v u => (m v (un v u)).1,?_⟩
    intro w hw g hg z hz
    rw [← agree w hw g hg] at hz
    exact src.pure _ hw _ hg z hz
  refine ⟨τ,d,?_,src,dst,agree,m⟩
  have cont : Continuous (fun g => ι (character τ g)) := d (LinearMap.trace ℂ V)
  intro g
  apply closure_minimal _ (cl.preimage cont) (dense g)
  rintro z ⟨w,hw,hz⟩
  change ι (character τ z) ∈ S
  rw [← character_of_charpoly (agree w hw z hz)]
  exact (prop w hw z hz).2.2

theorem controlled_companion (global : B.IsFunField F K)
    (hp : (p : F) ≠ 0) (hl : (ℓ : F) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ)
    (bad : Finset (P F K)) (un : ∀ v ∉ bad, ∀ g ∈ (places F K).inertia v, ρ g = 1)
    (cl : IsClosed S) (prop : ∀ v ∉ bad, ∀ g ∈ (places F K).frobenius v,
      PureAt ρ g ∧ UnitsAt ι.toRingHom ρ g ∧ ι (character ρ g) ∈ S)
    (hr : 0 < r) (kill : ∀ v ∈ bad, ∀ g ∈ (places F K).inertia v, ρ (g^r) = 1) :
    ∃ τ : Representation ℂ (GK K) V, PlaceContinuous ι.toRingHom τ ∧
      (∀ g, ι (character τ g) ∈ S) ∧
      (∀ v, ∀ g ∈ (places F K).inertia v, ρ g = 1 → τ g = 1) ∧
      ∀ v : P F K, (∀ i ∈ (places F K).inertia v, ρ i = 1) →
        ∀ g ∈ (places F K).frobenius v, (ρ g).charpoly = (τ g).charpoly := by
  obtain ⟨τ,d,tb,src,dst,agree,m⟩ :=
    controlled_open global hp hl c bad un cl prop
  exact ⟨τ,d,tb,curveTheorems.factors.inertia global hp hl c d src dst agree hr kill,
    fun v h => (m v h).2⟩

theorem controlled_tame (global : B.IsFunField F K)
    (hp : (p : F) ≠ 0) (hl : (ℓ : F) ≠ 0) (c : PlaceContinuous κ.toRingHom ρ)
    (bad : Finset (P F K)) (un : ∀ v ∉ bad, ∀ g ∈ (places F K).inertia v, ρ g = 1)
    (cl : IsClosed S) (prop : ∀ v ∉ bad, ∀ g ∈ (places F K).frobenius v,
      PureAt ρ g ∧ UnitsAt ι.toRingHom ρ g ∧ ι (character ρ g) ∈ S)
    {t : ℕ} (ht : t.Prime) [CharP F t]
    (kill : ∀ v, ∀ g ∈ (places F K).inertia v, Primary t g → ρ g = 1) :
    ∃ τ : Representation ℂ (GK K) V, PlaceContinuous ι.toRingHom τ ∧
      (∀ g, ι (character τ g) ∈ S) ∧
      (∀ v, ∀ g ∈ (places F K).inertia v, Primary t g → τ g = 1) ∧
      ∀ v : P F K, (∀ i ∈ (places F K).inertia v, ρ i = 1) →
        (∀ i ∈ (places F K).inertia v, τ i = 1) ∧
        ∀ g ∈ (places F K).frobenius v, (ρ g).charpoly = (τ g).charpoly := by
  obtain ⟨τ,d,tb,src,dst,agree,m⟩ :=
    controlled_open global hp hl c bad un cl prop
  refine ⟨τ,d,tb,?_,m⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  intro v g hg a
  apply Inertia.primary_trivial
    (ht.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff F t ℓ).mpr hl)).symm d a _ ht.pos
  apply curveTheorems.factors.unipotent global hp hl c d src dst agree v g hg
  rw [kill v g hg a,sub_self]
  exact ⟨1,pow_one _⟩

end CatLib.Frobenius.Gln
