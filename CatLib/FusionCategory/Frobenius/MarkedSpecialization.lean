/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:00:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousCusps

/-! # Arithmetic comparison for the line with 0, 1 and infinity removed -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}
variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}
variable {b : Fiber V W x l z} {η : Γ l z →* P}
variable {σ : RingAut k} {α : RingAut N}

def Controls (π : Γ k x →* P) (t : N) (η : Γ l z →* P) (v : L) : Prop :=
  ∀ {U : ValuationSubring N} {A : ValuationSubring L}, constants k U → U.valuation t < 1 →
    constants l A → A.valuation v < 1 → ∀ g ∈ Axis.stabilizing (Base l z) A,
    ∃ (e : P) (w : Γ k x), w ∈ Axis.stabilizing (Base k x) U ∧ π w = e * η g * e⁻¹

def PointLift (l : Type) [Field l] [Algebra l L] (v : L) (q : ℕ) (β : RingAut L) : Prop :=
  ∃ R : ValuationSubring L, constants l R ∧ R.valuation v < 1 ∧ AtCusp R q β

/-- The arithmetic data keep the difference of the two Frobenius lifts,
as well as their conjugation action. -/
structure Realization (π : Γ k x →* P) (l : Type) [Field l] [Algebra l L] (z : L)
    (q : ℕ) (F : P →* P) (f : P) where
  η : Γ l z →* P
  continuous : Continuous η
  onto : Surjective η
  outside : ∀ g ∈ Line.outside l z, η g = 1
  zero : Controls π x η z
  one : Controls π (1-x) η (1-z)
  β : RingAut L
  γ : Γ l z
  coord : β z = z
  base : ∀ d, β (algebraMap l L d) = algebraMap l L (d ^ q)
  first : PointLift l z q β
  second : PointLift l (1-z) q (γ.toRingEquiv * β)
  ratio : η γ = f
  acts : ∀ (g h : Γ l z), h.toRingEquiv = β * g.toRingEquiv * β⁻¹ → η h = F (η g)

variable {q : ℕ} {τ : RingAut l} {β : RingAut L}

theorem Semi.acts (a : Semi x α σ) (h : AtCusp V q σ) (pos : 0 < q) :
    ∃ r : V →+* V, Acts x α r q := by
  let r := (σ.toRingHom.comp V.subtype).codRestrict V.toSubring (fun v => (h.stable v).mpr v.2)
  refine ⟨r,a.on_x,fun u => a.base u.val,pos,fun u => ?_⟩
  rw [← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff,V.valuation_lt_one_iff]
  exact h.power u.val u.2

variable [IsAlgClosed l] [Algebra.IsAlgebraic (Base l z) L]

theorem realized_point {v : L} (c : Coord z v) (a : Semi z β τ)
    (pow : ∀ d, τ d = d^q) (h : Centered l v β) : PointLift l v q β := by
  obtain ⟨A,j,m,e⟩ := h
  exact ⟨A,j,m,c.special j m e (fun d => by rw [a.base,pow])⟩

variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]

variable [IsAlgClosed L] [Infinite l]

theorem Tower.realization (a : Tower p π) (tr : Transcendental k x)
    (tr' : Transcendental l z) (cof : Cofinal V) (e : ResidueField V ≃+* l)
    (power : ∀ d, τ d = d^q) (pos : 0 < q) (arith : AtCusp V q σ)
    (h : Semi x α σ) (F : P →* P) (eq : ∀ g, π (h.act g) = F (π g))
    (δ : Γ k x) (u : Centered k x α) (v : Centered k (1-x) (δ.toRingEquiv * α)) :
    Nonempty (Realization π l z q F (π δ)) := by
  obtain ⟨W,g⟩ := gauss_exists V (ind tr)
  have m : Model p V W π := ⟨a,tr,g,cof⟩
  obtain ⟨b⟩ := fiber g e tr'
  obtain ⟨η,y⟩ := m.comparison b
  obtain ⟨r,R⟩ := h.acts arith pos
  obtain ⟨B,c,t,f,j,w,lift⟩ := y.simultaneous m tr' power h R F eq δ .zero .one u v
  have z0 : (Coord.zero (x := x)).param b = z := b.on_x
  have z1 : (Coord.one (x := x)).param b = 1-z := by
    let X : W := ⟨x,g.vars ()⟩
    exact ((Coord.one (x := x)).image b (1-X) rfl).symm.trans (by
      rw [map_sub,map_one,show b.red X = z from b.on_x])
  rw [z0] at f
  rw [z1] at j
  refine ⟨η,y.continuous,y.onto,fun _ => y.off m,?_,?_,B,c,t.on_x,
    fun d => by rw [t.base,power],realized_point .zero t power f,
    realized_point .one (t.left c) power j,w,fun g g' h => ?_⟩
  · intro U A c h d v g j
    exact y.inertia m .zero c h d (by rw [z0]; exact v) j
  · intro U A c h d v g j
    exact y.inertia m .one c h d (by rw [z1]; exact v) j
  rw [show g' = t.act g from AlgEquiv.ext fun a => RingEquiv.congr_fun h a]
  exact lift _

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
