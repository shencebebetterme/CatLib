/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:52:18 +08:00
-/
import integrations.gln.LineCongruence
import CatLib.FusionCategory.Frobenius.SegmentParameters
import CatLib.FusionCategory.Frobenius.FiniteFieldDegree

/-! # Trace congruence at the endpoints of a segment -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace TameLine
open External.Companion.Affine External.Companion.Affine.NormalExtension
variable {J k V : Type} [Field k] [Finite k] [Finite J] {A : ProfiniteGrp.{0}}
    {M : NormalExtension (MvPolynomial J k)} {π : M.G →* A} {D : MvPolynomial J k}
    {t p ℓ r n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}
open Polynomial RatFuncValuations External.Companion.Evaluation
variable {B I F K : Type} [Field F] [Finite F] [CharP F t]
    [Field K] [Algebra F K] [IsAlgClosed K] [CharP K t] [Algebra.IsAlgebraic F K]
    [Finite B] [Finite I] {a : I → F} {b : B → F} {φ : K ≃+* K}
    {Y : MvPolynomial J k →+* F[X]}

variable (T : System t D π κ ι ρ S r)

include T in
theorem System.segment_bound (ind : Index V ι S δ n) (i : k →+* F) (x y : J → F)
    (nz : MvPolynomial.eval₂Hom i x D ≠ 0) (power : ∀ z, φ z = z ^ Nat.card F)
    (h : Ready t n (sampleBound t n) φ.toRingHom
      (segment ((algebraMap F K).comp i) (algebraMap F K ∘ x) (algebraMap F K ∘ y) D)) :
    dist (ι (reading π ρ (MvPolynomial.eval₂Hom i x)))
      (ι (reading π ρ (MvPolynomial.eval₂Hom i y))) ≤ δ := by
  let e := algebraMap F K
  let Y := segment i x y
  have yn : Y D ≠ 0 := by
    intro hy
    apply nz
    rw [← segment_zero i x y,RingHom.comp_apply,show segment i x y D = 0 from hy,map_zero]
  obtain ⟨I,B,_,_,b,a,size,inj,avoid,roots,ctrl,⟨l,hl⟩,⟨m,hm⟩⟩ := h
  choose a' ha using fun j => Affine.finite_range e (x := a j) ((power _).symm.trans (ctrl.1 j))
  choose b' hb using fun j => Affine.finite_range e (x := b j)
    ((power _).symm.trans (ctrl.2.1 (some j)))
  have cover : Covers K b' (Y D) := by
    intro z hz
    obtain ⟨j,hj⟩ := roots z (by
      rw [← segment_map,RingHom.comp_apply]
      change eval z ((Y D).map e) = 0
      rw [eval_map]
      exact hz)
    exact ⟨j,hj.trans (hb j).symm⟩
  have ctr : Control t n (centers (e ∘ b')) (e ∘ a') φ.toRingHom := by
    rw [show e ∘ b' = b from funext hb,show e ∘ a' = a from funext ha,
      show centers b = includeInfinity b by funext j; cases j <;> rfl]
    exact ctrl
  have ha' : Function.Injective a' := fun j j' h =>
    inj ((ha j).symm.trans ((congrArg e h).trans (ha j')))
  have av : ∀ j k, a' j ≠ b' k := fun j k h =>
    avoid j k ((ha j).symm.trans ((congrArg e h).trans (hb k)))
  have z := T.line (Y := Y) ind yn cover power ctr ha' av size l m
  rw [show a' l = 0 from e.injective ((ha l).trans (hl.trans (map_zero e).symm)),
      show a' m = 1 from e.injective ((ha m).trans (hm.trans (map_one e).symm))] at z
  unfold fiberAt Y at z
  rwa [segment_zero,segment_one] at z

end TameLine
end CatLib.Frobenius.Gln
