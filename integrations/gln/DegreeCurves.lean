/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:49:05 +08:00
-/
import integrations.gln.RankinBounds
import integrations.gln.ZetaGenus
import integrations.gln.Density

/-! # Trace fields and congruences on the special fiber -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module Filter Rankin
open PadicSections.G PadicSections.G.FunctionFieldLanglands PadicSections.G.PurityGeneralLinear

variable {G B V : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {X : FrobeniusPoints A.Total} {π : Representation ℂ A.Total V}
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

/-- Only one fixed representation occurs in this estimate. Irreducibility
of its restrictions can be checked with a single finite quotient. -/
def DetectingSlices {H : Type} [Group H] [TopologicalSpace H] (X : FrobeniusPoints H)
    (κ : ℂ ≃+* PadicAlgCl p) (ρ : Representation ℂ H V) : Prop :=
  ∃ q : ℕ, 1 < q ∧ ∀ b : ℕ, 0 < b → ∀ w ∈ X.points b,
    ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, ∀ a ∈ X.points (m+b),
      ∃ L : Slice X p q (C*m), L.Through b w ∧ L.Through (m+b) a ∧
        (pull ρ L.map).IsIrreducible ∧ CurveTame L.omitPlaces (adicMatrices κ (pull ρ L.map))

theorem DetectingSlices.estimates {H : Type} [Group H] [TopologicalSpace H]
    {Y : FrobeniusPoints H} {ρ : Representation ℂ H V}
    (th : CurveTheorems) (curves : DetectingSlices Y κ ρ)
    (dense : Dense Y.forward) (cover : Y.Exhaustive)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    Y.RankinTests (character ρ) := by
  obtain ⟨q,hq,through⟩ := curves
  obtain ⟨b,hb,w,hW,hw⟩ := nonzero_point dense cover c ir
  obtain ⟨C,hC⟩ := through b hb w hW
  refine ⟨q,finrank ℂ V * finrank ℂ V * C + b,b,by exact_mod_cast hq,hb,?_⟩
  filter_upwards [hC,eventually_ge_atTop 1] with m curves hm
  intro g small a ha nz
  obtain ⟨L,⟨y,hy⟩,⟨x,hx⟩,irr,ram⟩ := curves a ha
  obtain ⟨σ,hσ,u,mat⟩ := L.system c irr det ram
  obtain ⟨sq,e⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card L.k : PadicAlgCl p)
    (show 0 < 2 by decide)
  obtain ⟨F,T,f,t,r,equiv⟩ := th.conjugate L.global L.hp e κ g L.nonempty σ hσ u
  let io := κ.symm.toRingHom
  have wy : value io F y = character ρ w := Rankin.Point.trace hy hb mat (r y.v (mt LocalFactorRoots.mS.2 y.mem))
  have ax : value io F x = character ρ a := Rankin.Point.trace hx (by omega) mat (r x.v (mt LocalFactorRoots.mS.2 x.mem))
  have ny : value io F y ≠ 0 := wy.symm ▸ hw
  have ey : value io T y = value io F y := by
    rw [equiv y,wy,small b hb (by omega) w hW]
  have eq : ∀ z : Point L.k L.K (B2.sS L.omitPlaces) m, value io T z = value io F z := by
    intro z
    obtain ⟨i,hi,rep⟩ := L.images m hm z
    rw [equiv z,Rankin.Point.trace rep hm mat (r z.v (mt LocalFactorRoots.mS.2 z.mem)),small m hm (by omega) i hi]
  have zeta := ZetaBound.of_genus th.differentials L.global L.hp L.complexity
  obtain ⟨diag⟩ := th.estimate L.global L.hp e zeta f f hb hm y ny rfl
  obtain ⟨mixed⟩ := th.estimate L.global L.hp e zeta f t hb hm y ny ey
  have sqn : sq^2 ≠ 0 := e ▸ Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have esq : io (sq^2) = ((Nat.card L.k : ℝ) : ℂ) := by simp [e]
  have cmp := Rankin.comparison diag mixed hm esq sqn y ny ey x
    (ax.symm ▸ nz : value io F x ≠ 0) eq
  rw [equiv x,ax,L.card] at cmp
  exact cmp

theorem DegreeCurves.estimates (th : CurveTheorems) (curves : DegreeCurves X p)
    (dense : Dense X.forward) (cover : X.Exhaustive)
    (c : PlaceContinuous κ.toRingHom π) (ir : π.IsIrreducible) (det : determinantFinite π) :
    X.RankinTests (character π) := by
  refine DetectingSlices.estimates th ?_ dense cover c ir det
  obtain ⟨q,hq,u⟩ := curves
  refine ⟨q,hq,fun b hb w hw => ?_⟩
  obtain ⟨C,h⟩ := u b hb w hw
  refine ⟨C,h.mono fun m z x hx => ?_⟩
  obtain ⟨L,a,b⟩ := z x hx
  exact ⟨L.toSlice,a,b,irreducible_pull_dense c L.onto.denseRange ir,
    L.toSlice.tame (j := MonoidHom.id _) L.tame.tame π κ⟩

variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]

theorem CurveTheorems.tests (th : CurveTheorems) (d : DenseRange s)
    (curves : ThroughCurves X.forward p ℓ) (cover : X.Exhaustive)
    (bounded : DegreeCurves X p)
    (towers : ∀ ρ : Representation ℂ A.Total V, PlaceContinuous κ.toRingHom ρ →
      ρ.IsIrreducible → determinantFinite ρ →
      FiberTower (A := ProfiniteGrp.of A.Total) ι.toRingHom X.forward ρ)
    (source : X.Weights V A.embed κ) (target : X.Weights V A.embed ι) :
    Tests V κ ι A X := by
  have cc := curves.enough th.langlands X.powers
  have h := FiberTests.of_estimates d cc cover (fun ρ c ir det =>
    ⟨towers ρ c ir det,bounded.estimates th cc.dense cover c ir det⟩) source target
  exact ⟨curves,h.near,source,target⟩

end CatLib.Frobenius.Gln
