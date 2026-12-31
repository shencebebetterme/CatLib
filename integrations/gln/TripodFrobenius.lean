/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:10:52 +08:00
-/
import integrations.gln.TripodCentralizer
import Lean.Util.CollectAxioms

/-! # Realizing a Teichmüller pair on the marked special fiber -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] scalarTower algebraic galois

variable {π : Map} {j : Qb →+* ℂ} {p : ℕ}
  {m : ProfiniteInt₃} {f r : F2} {t : RatFuncClosure₂}
  {σ : Qb ≃ₐ[ℚ] Qb} {α : RingAut RatFuncClosure₂}


theorem two_places (h : Mark j π) (a : IsGrothendieckTeichmullerPair m f)
    (s : Ind π σ (act m f)) :
    ∃ (β : RingAut RatFuncClosure₂) (b : Semi tt β σ.toRingEquiv) (δ : Geom),
      Centered Qb tt β ∧ Centered Qb (1-tt) (δ.toRingEquiv * β) ∧
      mark π δ = f ∧ ∀ g, mark π (b.act g) = act m f (mark π g) := by
  obtain ⟨α,jα,c⟩ := s
  have b : Semi tt α.toRingEquiv σ.toRingEquiv := ⟨α.commutes RatFunc.X,jα⟩
  have d (g : Geom) : mark π (b.act g) = act m f (mark π g) :=
    c (geo g) (geo (b.act g)) (AlgEquiv.ext fun _ => rfl)
  obtain ⟨w,e⟩ := onto h f
  obtain ⟨g,t,u⟩ := center a (.inl rfl) .zero h.zero b
    (fun s y => by rw [d,y,act,K.ev_x])
  obtain ⟨l,r,v⟩ := center a (.inr rfl) .one h.one (b.left w) (fun s y => by
    rw [b.act_left,map_mul,map_mul,map_inv,d,y,e,act,K.ev_y]
    group)
  refine ⟨_,b.left g,l*w*g⁻¹,u,?_,by rw [map_mul,map_mul,map_inv,t,r,e,one_mul,inv_one,mul_one],
    fun s => by rw [b.act_left,map_mul,map_mul,map_inv,d,t,one_mul,inv_one,mul_one]⟩
  change Centered _ _ (l.toRingEquiv * w.toRingEquiv * g.toRingEquiv⁻¹ *
    (g.toRingEquiv * α.toRingEquiv))
  rwa [mul_assoc,mul_assoc,inv_mul_cancel_left]

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}
variable [IsAlgClosed l] [Infinite l] [IsAlgClosed L] [Algebra.IsAlgebraic (Base l z) L]
variable {V : ValuationSubring Qb} {q : ℕ} {τ : RingAut l}

open IsLocalRing

/-- The special arithmetic Frobenius acts by the given pair on the prime-to-p
quotient. The image of the difference of two point lifts is exactly the
second coordinate of the pair. -/
theorem realize (hp : p.Prime) [CharP (ResidueField V) p] [Infinite (ResidueField V)]
    (h : Mark j π) (a : IsGrothendieckTeichmullerPair m f)
    (s : Ind π σ (act m f)) (v : Cofinal V) (e : ResidueField V ≃+* l)
    (u : AtCusp V q σ.toRingEquiv) (pos : 0 < q)
    (tr : Transcendental l z) (pw : ∀ d, τ d = d^q) :
    ∃ F : P p →* P p, Continuous F ∧
      (∀ g, F (proj p g) = proj p (act m f g)) ∧
      Nonempty (Realization (map π p) l z q F (proj p f)) := by
  have : IsAlgClosed Qb := Rational.closed ℚ
  obtain ⟨β,b,δ,c,d,y,r⟩ := two_places h a s
  obtain ⟨F,t,i⟩ := (primeToGroup_away (P := F2) hp).factor
    (s := (proj p).comp (act m f).toMonoidHom)
    (primeToMap_continuous.comp (act m f).continuous)
  have w := (tower h hp).realization (Rational.tr ℚ) tr v e pw pos u b F
    (fun g => by rw [map,MonoidHom.comp_apply,MonoidHom.comp_apply,i,r]; rfl) δ c d
  rw [show map π p δ = proj p f from congrArg _ y] at w
  exact ⟨F,t,i,w⟩

open Lean in
run_cmd do
  for name in [``geo_onto, ``tower, ``normalizer,
      ``two_places, ``realize] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
