/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:38:30 +08:00
-/
import integrations.gln.AffineCongruence
import integrations.gln.ChartCurves
import CatLib.FusionCategory.Frobenius.CurvePowers

/-! # Companions on principal opens in arbitrary dimension

Finite determinant and a uniform tame power bound on restrictions
to curves suffice. No fibration, ordered cover or comparison with
a topological fundamental group is used.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open scoped Classical

variable {J k V : Type} [Field k] [Finite k] [Finite J]
    [IsIntegrallyClosed (MvPolynomial J k)] {D : MvPolynomial J k}
    {t p ℓ r : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "A₀" => NormalExtension.fullGroup M₀ D
local notation "π₀" => NormalExtension.project M₀ D
local notation "U₀" => NormalExtension.unramified M₀ D

variable {ρ : Representation ℂ ((NormalExtension.generic (MvPolynomial J k)).fullGroup D) V}
    (b : ∃ n : ℕ+, Nonempty (Point D t n))
    (o : (NormalExtension.generic (MvPolynomial J k)).CurveOrders D
      (ρ.asGroupHom.comp ((NormalExtension.generic (MvPolynomial J k)).project D)) r)
    (hr : 0 < r) (ne : (r : k) ≠ 0) (hp : p ≠ t) (hl : ℓ ≠ t)

include o hr ne hp hl in
omit [FiniteDimensional ℂ V] in
theorem tame_slicing :
    FiniteSlicing (((U₀).classes t).tests b) p ℓ ρ.asGroupHom := by
  have m : Line.PolynomialMaps ((U₀).classes t) ρ.asGroupHom := by
    intro f nz
    obtain ⟨W⟩ := Line.realization ((M₀).continuous_project D) nz U₀
    refine ⟨⟨W.map,W.cont,Line.outside W U₀ nz,⟨?_,r,hr,ne,?_⟩,Line.value W U₀⟩⟩
    · intro v hv g hg
      rw [MonoidHom.comp_apply,Line.outside W U₀ nz v hv g hg,map_one]
    intro v _ g h
    exact CurveMap.orders W (PadicSections.G.ratFunc_isFunField k) (Line.param_nonzero nz)
      o v g h
  exact (m.interpolation b hp hl).finite ⟨_,rfl⟩
    (dense_affine U₀ ((M₀).continuous_project D) ((M₀).surjective_project D) b)

include o hr ne hp hl in
theorem affine_companion (ι : ℂ ≃+* PadicAlgCl ℓ)
    (ct : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    (∀ z ∈ (((U₀).classes t).tests b).forward, AbsolutelyPureAt ρ z ∧ UnitsAt ι.toRingHom ρ z) ∧
      ∃ τ : Representation ℂ A₀ V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
        determinantFinite τ ∧ (M₀).CurveOrders D (τ.asGroupHom.comp π₀) r ∧
        ∀ z ∈ (((U₀).classes t).tests b).forward, (ρ z).charpoly = (τ z).charpoly := by
  have := quotient_disconnected ((M₀).relations D) inferInstance
  let σ : Representation ℂ (Module.End ℂ V)ˣ V := Units.coeHom _
  have test := tame_slicing b o hr ne hp hl
  have l : Listed (((U₀).classes t).tests b) := ⟨_,rfl⟩
  have val := test.values (π := σ) l ι ct ir det
  have pur : ∀ z ∈ (((U₀).classes t).tests b).forward, PureAt ρ z :=
    fun z hz => (val z hz).1.pureAt
  obtain ⟨E,_,tr⟩ := test.trace_field (π := σ) l ι ct ir det
  obtain ⟨S,cl,bd,valid⟩ := Controlled.exists_of_field (A := A₀) (ρ := ρ) ι
    (fun z hz => (val _ hz).2) pur E tr
  have sys : TameLine.System t D (π₀) κ ι ρ S r := by
    refine ⟨(M₀).continuous_project D,U₀,ct,hp,hl,hr,?_,o,cl,bd,fun n g m => ?_⟩
    · exact mt (CharP.cast_eq_zero_iff k t r).mpr ne
    exact valid _ (((U₀).forward_iff ((M₀).surjective_project D) b _).mpr ⟨n,g,m,rfl⟩)
  obtain ⟨τ,ct',ir',det',poly⟩ := test.glue (π := σ) l ct ir det
    (sys.near b (MonoidHom.id _) (fun _ => rfl))
  refine ⟨val,τ,ct',ir',det',?_,poly⟩
  intro g m
  let C := NormalExtension.constants (algebraMap k R₀)
  obtain ⟨a,_,e⟩ := C.on_open D
  have h := CurveMap.puncture_of_curve U₀ ((M₀).surjective_project D) b hp hl o hr
    ((M₀).continuous_project D) C a e (curve_pow m r)
  exact Units.ext (h.seen.trivial (π := σ) (o _ m) ct ct' pur poly)

open Lean in
run_cmd do
  for name in [``tame_slicing, ``affine_companion] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
