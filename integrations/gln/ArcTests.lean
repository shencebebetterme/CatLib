/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:23:06 +08:00
-/
import integrations.gln.ArcIndex
import integrations.gln.ArcElements

/-! # Constructing the local Taylor test from a polynomial specialization -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation External.Companion.Affine External.Companion.Affine.Jets
open HE FunctionFieldLFunctionRoots₂
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Polynomial
variable {k J : Type} [Field k] {N : OpenNormalSubgroup (GK (RatFunc k))}
    {f : J → k[X]} {p n : ℕ} [Fact p.Prime] [CharP k p]
    {b D : MvPolynomial J k} {s : LiftRing (MvPolynomial J k)}
    {P : Polynomial (MvPolynomial J k)}
local notation "Ω₀" => Cl (RatFunc k)
local notation "R₀" => MvPolynomial J k
local notation "S₀" => LiftRing R₀
local notation "inc" => algebraMap R₀ S₀
open External.Companion.Affine.NormalExtension
local notation "M₀" => NormalExtension.generic R₀
local notation "K₀" => AlgebraicClosure k
variable [Finite k] [IsIntegrallyClosed (MvPolynomial J k)] {m : J → ℕ}
    {A : Type} [Group A] [TopologicalSpace A]
    {π : (NormalExtension.generic (MvPolynomial J k)).G →* A}
    {x : J → AlgebraicClosure k} {c : AlgebraicClosure k}

theorem arc_test (C : Specialization π (Line.parameter f) Ω₀)
    (ne : Line.parameter f b ≠ 0)
    (e : eval₂ inc (s^(p^(n+1))) P = inc b ^ (p^(n+1)) * s)
    (fixed : ∀ σ ∈ N, ∀ g : Deck R₀, σ (C.point (g • s)) = C.point (g • s))
    (eval : ∀ j, aeval c (f j) = x j) (good : MvPolynomial.aeval x D ≠ 0)
    (shape : ∀ j, ∃ u, f j = u^(p^(n+1)) + X^(p^(m j)))
    (unr : ∀ v, CurveMap.Good D (Line.parameter f) v →
      ∀ g ∈ (places k (RatFunc k)).inertia v, g ∈ N) :
    Jets.Test p (n+1) m b s x := by
  obtain ⟨j,i,H,tower⟩ := closure_tower k K₀
  obtain ⟨fd,sep,_⟩ := field_properties (RatFunc K₀) N
  let E := extension K₀ N
  let := ((algebraMap (RatFunc K₀) E).comp (algebraMap K₀ (RatFunc K₀))).toAlgebra
  have : IsScalarTower K₀ (RatFunc K₀) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K₀ _).injective p
  obtain ⟨w,l⟩ := exists_above (E := E) (some c)
  obtain ⟨W,hw⟩ := exists_valuationSubring_comap_algebraMap_eq₃ (Ω := Ω₀) w.val
  have ord := unramified_index (p := p) H l hw eval good unr
  let y : S₀ →+* Ω₀ := C.point
  let a := algebraMap E Ω₀
  refine ⟨E,Ω₀,inferInstance,inferInstance,coordinates K₀ E f,a,y,order w,
    shift (coord K₀ E) c,?_,?_,shift_ne_zero c,ord,arc_shape shape c,
    centers_division l eval,fun g => ?_⟩
  · exact RingHom.ext fun r => (C.above r).trans (H.coordinates (N := N) f r).symm
  · intro bad
    have t := H.coordinates (N := N) f b
    rw [bad,map_zero] at t
    exact ne ((map_eq_zero_iff _ (algebraMap (RatFunc k) Ω₀).injective).mp t.symm)
  have m : y (g • s) ∈ arith N := arith_mem y C.above ne e fixed g
  let d : E := ⟨y (g • s),IntermediateField.subset_adjoin _ _ m⟩
  refine ⟨d,rfl,(regular _ _ _).mpr ?_⟩
  rw [← hw,ValuationSubring.mem_comap]
  exact C.integral_at W (regular_above H l hw (f := f)) (g • s)

end CatLib.Frobenius.Gln.TameLine
