/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:58:11 +08:00
-/
import integrations.gln.LocalOnCurveImages
import integrations.gln.CurveInertiaTests
import CatLib.FusionCategory.Frobenius.OpenChart

/-! # Large eigenclasses on principal opens in affine space
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension adicCocycles
variable {J k V : Type} [Field k] [Finite k] [Finite J] {M : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : Constants M k}
  {p ℓ : ℕ} [Fact ℓ.Prime] [Fact p.Prime] [CharP k p]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ}

variable (X : OpenChart C D) (b : ∃ n : ℕ+, Nonempty (Point D p n))
  {ρ : Representation ℂ X.A V} {a : X.A}

theorem affine_local_weight (hp : ℓ ≠ p)
    (pow : X.d a = External.Companion.frobenius)
    (P₀ : InvariantForm ρ) (c : PlaceContinuous κ.toRingHom ρ)
    (tame : M.TameCurves D p X.π ρ.asGroupHom)
    (pure : ∀ x ∈ ((X.unramified.classes p).tests b).forward, PureAt ρ x)
    {r : ℂ} {z : adicCocycles κ.toRingHom (pull ρ X.i)}
    (ev : End.HasEigenvector ((X.inclusion.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp X.inclusion.continuous) a) r (mkClass _ _ z))
    (large : middleRadius (Nat.card k) ≤ ‖r‖) :
    ∀ x ∈ X.loops ⊤, ExactAt z x := by
  rintro x ⟨u,hu,_,e⟩
  obtain ⟨T,v,g,⟨w,hw,hg⟩,eq⟩ := CurveMap.test X.unramified X.onto b X.cont hu
  obtain ⟨n,hn,h⟩ := T.degrees C X.d X.degree v
  obtain ⟨size,deg⟩ := h w hw
  have nt : w ≠ ⊤ := fun m => v.property.2 (hw.symm.trans (congrArg below m))
  have po : OpenPure T.cut (pull ρ T.map) := by
    refine ⟨?_,fun y hy f hf => pure _ (T.images y hy f hf)⟩
    intro y hy f hf
    change ρ (T.map f) = 1
    rw [T.outside y hy f hf,map_one]
  have geo (f) (hf : InertAt f w) : T.map f ∈ X.i.range := by
    obtain ⟨y,m,ey⟩ := T.inertia v f ⟨w,hw,hf⟩
    rw [← ey,← X.exact_degree,MonoidHom.mem_ker,X.degree]
    exact C.valuation_inertia y (curve_valuation m)
  have kill (f) (hf : InertAt f w) (a : Primary p (T.map f)) : ρ (T.map f) = 1 := by
    obtain ⟨y,m,ey⟩ := T.inertia v f ⟨w,hw,hf⟩
    rw [← ey] at a ⊢
    exact congrArg Units.val (tame y m a)
  have power (f) (hf : FrobAt f w) : ∃ y, T.map f = X.i y * a^n := by
    have m : T.map f * (a^n)⁻¹ ∈ X.i.range := by
      rw [← X.exact_degree,MonoidHom.mem_ker,map_mul,map_inv,map_pow,deg f hf,pow,mul_inv_cancel]
    obtain ⟨y,hy⟩ := m
    exact ⟨y,by rw [hy,inv_mul_cancel_right]⟩
  obtain ⟨y,hy⟩ := local_on_image X.inclusion P₀ z T.global hp T.map T.cont c po
    Finite.one_lt_card hn nt size geo kill power ev large
  exact ⟨y,hy x ⟨g,mem_inertiaGroupAt_iff.mpr hg,eq.symm.trans e⟩⟩

theorem below_of_affine_rigidity (hp : ℓ ≠ p)
    (pow : X.d a = External.Companion.frobenius)
    (P₀ : InvariantForm ρ) (c : PlaceContinuous κ.toRingHom ρ)
    (tame : M.TameCurves D p X.π ρ.asGroupHom)
    (pure : ∀ x ∈ ((X.unramified.classes p).tests b).forward, PureAt ρ x)
    (rigid : LocalRigid κ.toRingHom (pull ρ X.i) (X.loops ⊤)) :
    X.inclusion.Below c a (middleRadius (Nat.card k)) := by
  intro r y ev
  obtain ⟨z,rfl⟩ := adicCocycles.onto y
  by_contra! large
  exact ev.2 (localRigid_iff.mp rigid z (affine_local_weight X b hp pow P₀ c tame pure ev large))

open Lean in
run_cmd do
  for name in [``affine_local_weight, ``below_of_affine_rigidity] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
