/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:59:35 +08:00
-/
import integrations.gln.CompatiblePlace

/-! # Conjugate positive-degree Frobenius elements using the Weil group
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open External External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line

variable {p : ℕ} [Finite k] {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

open Rational
local notation "Fr" => External.Companion.frobenius
variable {m : ℕ}

theorem cover_degrees {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {d : G →* ProInt} {x : G} (hd : Continuous d)
    (hm : 0 < m) (e : d x = Fr ^ m) (y : ProInt) :
    ∃ (i : ℕ) (z : G), z * x = x * z ∧ Fr ^ i * d z = y := by
  let B := {z : G | z * x = x * z}
  have cl : IsClosed B := isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)
  have : CompactSpace B := isCompact_iff_compactSpace.mp cl.isCompact
  let f : Fin m × B → ProInt := fun s => Fr ^ (s.1.val) * d s.2.val
  have t : Continuous f :=
    (continuous_of_discreteTopology (f := fun i : Fin m => Fr ^ i.val)).comp continuous_fst |>.mul
      (hd.comp (continuous_subtype_val.comp continuous_snd))
  suffices y ∈ range f by
    obtain ⟨⟨i,z⟩,b⟩ := this
    exact ⟨i,z.val,z.property,b⟩
  apply closure_minimal (s := Set.range (incl (Multiplicative ℤ))) _
    (isCompact_range t).isClosed (incl_dense _ y)
  rintro _ ⟨k,rfl⟩
  let n := k.toAdd
  let j := n % m
  have np : 0 < (m : ℤ) := by exact_mod_cast hm
  have hn : 0 ≤ j := Int.emod_nonneg _ np.ne'
  have l : j.toNat < m := by
    exact_mod_cast (show (j.toNat : ℤ) < m by rw [Int.toNat_of_nonneg hn];exact Int.emod_lt_of_pos _ np)
  refine ⟨(⟨j.toNat,l⟩,⟨x ^ (n/m),(Commute.refl x).zpow_left _⟩),?_⟩
  rw [← frobenius_zpow]
  change Fr ^ j.toNat * d (x ^ (n/m)) = Fr ^ n
  rw [map_zpow,e,← zpow_natCast,Int.toNat_of_nonneg hn,← zpow_natCast,
    ← zpow_mul,← zpow_add,Int.emod_add_mul_ediv]

variable (A : ThreePointSystem ℓ p k V ρ)

theorem lift_degree (d : Degree k) : d.d A.lift = Fr := by
  apply d.lift
  intro c
  simpa only [pow_one] using A.lift_const 1 c

theorem conjugator (g : geometric k) (hm : 0 < m) (u : absolute k) :
    ∃ (i : ℕ) (a : geometric k), let x := includeGeo k g * A.lift ^ m
      u * x * u⁻¹ = (includeGeo k a * A.lift ^ i) * x * (includeGeo k a * A.lift ^ i)⁻¹ := by
  obtain ⟨d⟩ := degree k
  have ge (b : geometric k) : d.d (includeGeo k b) = 1 := by
    rw [← MonoidHom.mem_ker,d.kernel]
    exact ⟨b,rfl⟩
  let x := includeGeo k g * A.lift ^ m
  have h : d.d x = Fr ^ m := by unfold x;rw [map_mul,ge,one_mul,map_pow,lift_degree]
  have : CompactSpace (absolute k) := absoluteGaloisCompact_holds _
  obtain ⟨i,z,c,t⟩ := cover_degrees d.continuous hm h (d.d u)
  have e : u * (A.lift^i*z)⁻¹ ∈ (includeGeo k).range := by
    rw [← d.kernel,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_pow,lift_degree,t,mul_inv_cancel]
  obtain ⟨a,b⟩ := e
  refine ⟨i,a,?_⟩
  dsimp only
  have r : includeGeo k a * A.lift ^ i = u * z⁻¹ := by rw [b]; group
  rw [r,mul_inv_rev,inv_inv]
  have hz : z⁻¹ * x * z = x := by rw [mul_assoc,← c,inv_mul_cancel_left]
  change u * x * u⁻¹ = (u * z⁻¹) * x * (z * u⁻¹)
  exact (congrArg (fun t => u * t * u⁻¹) hz.symm).trans (by group)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.cover_degrees, ``Modular.conjugator] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
