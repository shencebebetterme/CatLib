/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:13:26 +08:00
-/
import integrations.gln.CurveInertiaTests
import integrations.gln.AffineCongruence
import integrations.gln.ChartCurves

/-! # Tame companions on principal opens of affine space

Only the pro-p part of inertia is required to vanish on curves. The companion has the same unipotent inertia elements, including at the omitted places. No bound on the order of local monodromy is used.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension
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

omit [FiniteDimensional ℂ V] in
theorem slicing_of_tame
    (wild : TameCurves (A := A₀) (H := (Module.End ℂ V)ˣ) (M₀) D t (π₀) ρ.asGroupHom)
    (hp : p ≠ t) (hl : ℓ ≠ t) :
    FiniteSlicing (((U₀).classes t).tests b) p ℓ ρ.asGroupHom := by
  refine Interpolation.finite ?_ (j := ρ.asGroupHom) ⟨_,rfl⟩
    (dense_affine U₀ ((M₀).continuous_project D) ((M₀).surjective_project D) b)
  refine ⟨Nat.card k,D.totalDegree,Finite.one_lt_card,Line.away hl,?_⟩
  intro S w ne data
  obtain ⟨f,nz,bound,all⟩ := ((U₀).classes t).interpolate_points S w ne data
  obtain ⟨W⟩ := Line.realization ((M₀).continuous_project D) nz U₀
  have off := Line.outside W U₀ nz
  let L : Line.Pullback ((U₀).classes t) (1 : A₀ →* A₀) f nz :=
    ⟨W.map,W.cont,off,FiniteTame.unramified _ (fun _ _ _ => rfl),Line.value W U₀⟩
  refine ⟨(L.slice b (Line.nonzero hp)).weaken bound,?_,off,⟨?_,?_⟩⟩
  · intro n hn
    obtain ⟨pos,P,x,e,t⟩ := all n hn
    rw [← e]
    exact L.through b (Line.nonzero hp) _ P x t
  · intro v hv g hg
    change ρ.asGroupHom (W.map g) = 1
    rw [off v hv g hg,map_one]
  have base : CharP k t := inferInstance
  intro q hq ch v _ g hg a
  change CharP k q at ch
  have e : q = t := CharP.eq k ch base
  subst q
  exact CurveMap.primary (j := ρ.asGroupHom) (K := RatFunc k) (F := k) W
    (ratFunc_isFunField k) (Line.param_nonzero nz) wild (v := v) hg a

theorem affine_tame_companion
    (wild : TameCurves (A := A₀) (H := (Module.End ℂ V)ˣ) (M₀) D t (π₀) ρ.asGroupHom)
    (hp : p ≠ t) (hl : ℓ ≠ t) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (ct : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    (∀ z ∈ (((U₀).classes t).tests b).forward, AbsolutelyPureAt ρ z ∧ UnitsAt ι.toRingHom ρ z) ∧
      ∃ τ : Representation ℂ A₀ V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
        determinantFinite τ ∧ (M₀).TameCurves D t (π₀) τ.asGroupHom ∧
        (∀ z ∈ (M₀).curveInertia D, IsNilpotent (ρ ((π₀) z) - 1) ↔
          IsNilpotent (τ ((π₀) z) - 1)) ∧
        ∀ z ∈ (((U₀).classes t).tests b).forward, (ρ z).charpoly = (τ z).charpoly := by
  have := quotient_disconnected ((M₀).relations D) inferInstance
  let σ : Representation ℂ (Module.End ℂ V)ˣ V := Units.coeHom _
  have test := slicing_of_tame (ρ := ρ) b wild hp hl
  have l : Listed (((U₀).classes t).tests b) := ⟨_,rfl⟩
  have val := test.values (π := σ) l ι ct ir det
  have pur : ∀ z ∈ (((U₀).classes t).tests b).forward, PureAt ρ z :=
    fun z hz => (val z hz).1.pureAt
  obtain ⟨E,_,tr⟩ := test.trace_field (π := σ) l ι ct ir det
  obtain ⟨S,cl,bd,valid⟩ := Controlled.exists_of_field (A := A₀) (ρ := ρ) ι
    (fun z hz => (val _ hz).2) pur E tr
  have sys : TameLine.System t D (π₀) κ ι ρ S := by
    refine ⟨(M₀).continuous_project D,U₀,ct,hp,hl,wild,cl,bd,fun n g m => ?_⟩
    exact valid _ (((U₀).forward_iff ((M₀).surjective_project D) b _).mpr ⟨n,g,m,rfl⟩)
  obtain ⟨τ,ct',ir',det',poly⟩ := test.glue (π := σ) l ct ir det
    (sys.near b (MonoidHom.id _) (fun _ => rfl))
  exact ⟨val,τ,ct',ir',det',
    CurveMap.tame U₀ ((M₀).surjective_project D) b hp hl ((M₀).continuous_project D)
      ct ct' pur poly wild,
    fun _ m => CurveMap.unipotent U₀ ((M₀).surjective_project D) b hp hl
      ((M₀).continuous_project D) ct ct' pur poly m,poly⟩

open Lean in
run_cmd do
  for name in [``slicing_of_tame, ``affine_tame_companion] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
