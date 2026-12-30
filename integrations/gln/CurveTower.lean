/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:10:59 +08:00
-/
import integrations.gln.Vertical
import integrations.gln.DegreeCurves

/-! # Congruences from a tower of curves

The data used for this tower are maps, inertia, and Frobenius elements.
There is no choice of coefficient system on the individual fibers.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Filter Set Topology

/-- The step compares each test to its projection on a section using
two points on a common vertical curve. The group controlling their
quotient has a dense finitely generated subgroup. -/
inductive CurveTower (p ℓ : ℕ) : {A : ProfiniteGrp} → Set A → Prop where
  | point {D : Set ProInt} (gen : External.Companion.frobenius ∈ D)
      (powers : ∀ x ∈ D, ∃ n : ℤ, External.Companion.frobenius ^ n = x) :
      CurveTower p ℓ (A := ProfiniteGrp.of ProInt) D
  | curve {A : ProfiniteGrp} {D : Set A}
      (pres : Presentation (P := A) D p ℓ) : CurveTower p ℓ D
  | cover {A B : ProfiniteGrp.{0}} {D : Set A}
      (f : B →* A) (c : Continuous f) (o : IsOpenMap f)
      (tower : CurveTower p ℓ (f ⁻¹' D)) : CurveTower p ℓ D
  | step {A B F : ProfiniteGrp.{0}} {Γ : Type} [Group Γ] [Group.FG Γ]
      {D : Set A} {T : Set B}
      (s : Γ →* F) (d : DenseRange s)
      (π : A →* B) (c : Continuous π) (tests : MapsTo π D T)
      (σ : B →* A) (cs : Continuous σ) (sectionTests : MapsTo σ T D)
      (coord : A → F) (at_one : Tendsto coord (𝓝 1) (𝓝 1))
      (fibers : ∀ x ∈ D, ∃ (P : ProfiniteGrp) (U : Set P) (m : P →* A)
        (j : F →ₜ* P) (t : P), Continuous m ∧ MapsTo m U D ∧
          t ∈ U ∧ j (coord x)*t ∈ U ∧ m t = σ (π x) ∧ m (j (coord x)*t) = x ∧
          Nonempty (Presentation (P := P) U p ℓ))
      (base : CurveTower p ℓ T) : CurveTower p ℓ D

variable {G B V : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A.Total V} {X : FrobeniusPoints A.Total}

theorem CurveTower.lifts (th : CurveTheorems) (d : DenseRange s)
    (c : PlaceContinuous κ.toRingHom ρ)
    {H : ProfiniteGrp} {D : Set H} (tower : CurveTower (A := H) p ℓ D)
    (f : H →* A.Total) (cf : Continuous f)
    (u : ∀ x ∈ D, UnitsAt ι.toRingHom ρ (f x)) (pur : ∀ x ∈ D, PureAt ρ (f x)) :
    FiberTower (A := H) ι.toRingHom D (pull ρ f) := by
  induction tower with
  | point gen powers =>
    exact FiberTower.of_procyclic powers (u _ gen)
  | curve pres =>
    obtain ⟨τ,t,e⟩ := pres.lift th.langlands th.tensor th.factors d c cf u pur
    exact .start τ t e
  | cover g cg o _ ih =>
    exact .cover g o (ih (f.comp g) (cf.comp cg) (fun x hx => u _ hx) (fun x hx => pur _ hx))
  | step b db π cp tests σ cs st coord one fibers _ ih =>
    refine .step b db π cp tests σ st coord one ?_
      (ih (f.comp σ) (cf.comp cs) (fun x hx => u _ (st hx)) (fun x hx => pur _ (st hx)))
    intro x hx
    obtain ⟨P,U,m,j,t,cm,mt,a,b,h,k,⟨pres⟩⟩ := fibers x hx
    obtain ⟨τ,ct,e⟩ := pres.lift th.langlands th.tensor th.factors d c (f := f.comp m)
      (cf.comp cm) (fun z hz => u _ (mt hz)) (fun z hz => pur _ (mt hz))
    exact ⟨⟨P,m,cm,U,pres.dense,mt⟩,j,t,a,b,h,k,τ,ct,e⟩

variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]

/-- Obtain the identity congruence from curve data that are independent
of the representation. -/
theorem CurveTheorems.geometric_tests (th : CurveTheorems) (d : DenseRange s)
    (curves : ThroughCurves X.forward p ℓ) (cover : X.Exhaustive)
    (bounded : DegreeCurves X p)
    (tower : CurveTower (A := ProfiniteGrp.of A.Total) p ℓ X.forward)
    (source : X.Weights V A.embed κ) (target : X.Weights V A.embed ι) :
    Tests V κ ι A X := by
  refine th.tests d curves cover bounded ?_ source target
  intro π c ir det
  have tests := curves.enough th.langlands X.powers
  exact tower.lifts th d c (MonoidHom.id _) continuous_id
    (tests.unitsAt d c ir det ι) (tests.pure d c ir det ι)

end CatLib.Frobenius.Gln
