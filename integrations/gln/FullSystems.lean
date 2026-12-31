/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:39:50 +08:00
-/
import integrations.gln.AffineCompanion
import integrations.gln.OpenCompanions

/-! # Companions on quotients with relations from inertia on curves -/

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

variable {B : ProfiniteGrp.{0}} {φ : B ≃ₜ* B} (U : ArithmeticAction φ)
    {j : (NormalExtension.generic (MvPolynomial J k)).Fundamental D →* U.Total}

theorem affine_tests (b : ∃ n, Nonempty (Point D t n)) (cj : Continuous j)
    (sj : Function.Surjective j) (o : (M₀).CurveOrders D (j.comp π₀) r)
    (hr : 0 < r) (ne : (r : k) ≠ 0) (hp : p ≠ t) (hl : ℓ ≠ t)
    (h : GeneratedByInertia j (((U₀).classes t).tests b).forward p ℓ)
    (rig : CarriesRigidity V U.embed (j '' (((U₀).classes t).tests b).forward) κ ι) :
    RealizedTests V κ ι U (projectPoints (((U₀).classes t).tests b) j) := by
  have de := sj.denseRange.dense_image cj
    (dense_affine U₀ ((M₀).continuous_project D) ((M₀).surjective_project D) b)
  refine ⟨de,?_,rig⟩
  intro ρ c ir det
  have u := c.comp cj
  have a := irreducible_pull_dense c sj.denseRange ir
  have orders : (M₀).CurveOrders D ((pull ρ j).asGroupHom.comp π₀) r :=
    fun g m => Units.ext ((congrArg ρ (o _ m)).trans (map_one _))
  obtain ⟨val,τ,ct,it,_,_,poly⟩ := affine_companion (ρ := pull ρ j) b orders hr ne hp hl ι
    u a (det.pull j)
  have pur : ∀ z ∈ (((U₀).classes t).tests b).forward, PureAt (pull ρ j) z :=
    fun z hz => (val z hz).1.pureAt
  obtain ⟨σ,cs,eq⟩ := h.factor cj sj u ct pur poly
  subst τ
  have agree : ∀ z ∈ j '' (((U₀).classes t).tests b).forward, (ρ z).charpoly = (σ z).charpoly := by
    rintro _ ⟨x,m,rfl⟩
    exact poly x m
  refine ⟨?_,σ,cs,irreducible_of_pull j it,finite_det_of_charpoly de cs det agree,agree⟩
  rintro _ ⟨x,m,rfl⟩
  exact pur x m

end CatLib.Frobenius.Gln
