/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:44:30 +08:00
-/
import integrations.gln.ChartCurves
import integrations.gln.OpenCompanions

/-! # The companion argument for the chart quotient

The arithmetic and geometric presentations are defined by the
normalization and inertia along curves. The congruence argument
and the cohomology argument may use different towers and different
lifts of Frobenius.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open scoped Classical
namespace Chart
variable {J k : Type} [Field k] [Finite k] [Finite J] {P : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : NormalExtension.Constants P k} {X : OpenChart C D}
  {H : Subgroup P.G} {r m t p ℓ : ℕ} [Fact t.Prime] [CharP k t]
  {φ : X.quotient H r ≃ₜ* X.quotient H r} (Y : OpenChart.Action X H r φ)
  (U : ArithmeticAction φ) (b : ∃ n : ℕ+, Nonempty (Point D t n))
  (labels : ∀ g : P.G, g^m ∈ H) (hr : 0 < m*r) (ne : ((m*r : ℕ) : k) ≠ 0)

/-- The cohomology tower can use any arithmetic Frobenius lift. -/
def Vertical (X : OpenChart C D) (b : ∃ n : ℕ+, Nonempty (Point D t n)) : Prop :=
  ∃ (a : X.A) (E : Set (X.A × ℕ)), X.d a = External.Companion.frobenius ∧
    CohomologyTower t (Nat.card k) X.i E a ∧
    ∀ x n, (x,n) ∈ E → x⁻¹ ∈ ((X.unramified.classes t).tests b).forward

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [Group.FG G] [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ} (hp : p ≠ t) (hl : ℓ ≠ t)

include labels hr ne hp hl in
theorem carries (h : Vertical X b) :
    CarriesRigidity V U.embed (Y.j U '' ((X.unramified.classes t).tests b).forward) κ ι := by
  obtain ⟨a,E,da,tower,pts⟩ := h
  have e : Y.a * a⁻¹ ∈ X.d.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,Y.degree,da,mul_inv_cancel]
  rw [X.exact_degree] at e
  obtain ⟨g,hg⟩ := e
  have q : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have comp : X.inclusion.ComparesFirst κ.toRingHom ι.toRingHom E (X.i g * a)
      (middleRadius (Nat.card k)) := NormalInclusion.ComparesFirst.lift
    (tower.compares (κ := κ) (ι := ι) hp hl q X.inclusion) g
  rw [hg,inv_mul_cancel_right] at comp
  exact (kernel Y U b labels hr hp hl).rigidity_of_comparison (Y.square U) (Y.exact U)
    hp hl q (Y.lift U) comp pts (detect Y U b labels hr ne)

include labels hr ne hp hl in
theorem construction (tower : TangentialTower (P := X.A) p ℓ (Y.j U)
    ((X.unramified.classes t).tests b).forward) :
    OpenConstruction (projectPoints ((X.unramified.classes t).tests b) (Y.j U)).forward p ℓ :=
  ⟨X.A,Y.j U,_,Y.cont U,Y.onto U,rfl,⟨_,rfl⟩,slicing Y U b labels hr ne hp hl,tower,
    (kernel Y U b labels hr hp hl).inertia (Y.square U) (Y.exact U)⟩

include labels hr ne hp hl in
theorem realized {s : G →* X.quotient H r} (d : DenseRange s)
    (tower : TangentialTower (P := X.A) p ℓ (Y.j U) ((X.unramified.classes t).tests b).forward)
    (vert : Vertical X b) :
    RealizedTests V κ ι U (projectPoints ((X.unramified.classes t).tests b) (Y.j U)) :=
  (construction Y U b labels hr ne hp hl tower).realized d
    (carries Y U b labels hr ne hp hl vert)

end Chart

open Lean in
run_cmd do
  for name in [``Chart.carries, ``Chart.construction, ``Chart.realized] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
