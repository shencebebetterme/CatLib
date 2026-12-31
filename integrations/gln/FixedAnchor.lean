/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:54:48 +08:00
-/
import integrations.gln.PointPairs
import CatLib.FusionCategory.Frobenius.LimitDegrees

/-! # A fixed comparison point for limits of Frobenius elements -/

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

open External.Companion.Evaluation
local notation "K₀" => AlgebraicClosure k
local notation "R₀" => MvPolynomial J k
variable {d : ℕ+} {x y : J → AlgebraicClosure k} {g h : M.G}

omit [Finite J] in
theorem fixed_lift (M : NormalExtension (MvPolynomial J k)) (a : Point D t d) :
    ∃ y, Residual M D d y (M.atPoint (evalPoint a)).g := by
  let E := Ext k t d
  let i : E →ₐ[k] K₀ := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  let j : AlgebraicClosure E →ₐ[E] K₀ := IsAlgClosed.lift
  let X := M.atPoint (evalPoint a)
  have eq : i.toRingHom.comp (evalPoint a) = MvPolynomial.eval₂Hom (algebraMap k K₀) (i ∘ a.val) := by
    change i.toRingHom.comp (MvPolynomial.eval₂Hom (algebraMap k E) a.val) = _
    rw [map_eval,show i.toRingHom.comp (algebraMap k E) = algebraMap k K₀ from RingHom.ext i.commutes]
    rfl
  refine ⟨i ∘ a.val,?_,j.toRingHom.comp X.point,fun r => ?_,fun s => ?_⟩
  · rw [← eq,RingHom.comp_apply]
    exact (map_ne_zero_iff _ i.injective).mpr a.property
  · rw [RingHom.comp_apply,X.above,← eq]
    exact j.commutes _
  rw [RingHom.comp_apply,X.fr,map_pow,FiniteField.natCard_extension]
  rfl

omit [Finite J] [Finite k] in
theorem Residual.powers (m : Residual M D d x g) {d' : ℕ+} {j : ℕ}
    (e : d'.val = d.val * j) : Residual M D d' x (g^j) := by
  obtain ⟨z,u,eu,fr⟩ := m
  refine ⟨z,u,eu,fun a => ?_⟩
  rw [e,pow_mul]
  clear e
  induction j with
  | zero => rw [pow_zero,one_smul,pow_zero,pow_one]
  | succ j ih => rw [pow_succ',mul_smul,fr,ih,← pow_mul,pow_succ]

variable (T : System t D π κ ι ρ S r)

omit [Finite J] in
include T in
theorem System.anchor (a : Point D t d) (pos : 0 < δ) :
    ∃ (y : J → K₀) (l : ℕ+), MvPolynomial.eval₂Hom (algebraMap k K₀) y D ≠ 0 ∧
      ∀ m : ℕ+, l.val ∣ m.val → ∃ h : M.G, Residual M D m y h ∧
        dist (ι (character ρ (π h)⁻¹)) (ι (character ρ 1)) ≤ δ := by
  let g := (M.atPoint (evalPoint a)).g
  obtain ⟨y,fr⟩ := fixed_lift M a
  obtain ⟨l,hl⟩ := unit_multiple (T.valid d g (M.occurs_at a)).unit pos
  refine ⟨y,d*l,fr.1,fun m e => ?_⟩
  obtain ⟨j,hj⟩ := e
  change m.val = d.val * l.val * j at hj
  rw [mul_assoc] at hj
  refine ⟨g^(l.val*j),fr.powers hj,?_⟩
  rw [map_pow,← inv_pow]
  exact hl _ (dvd_mul_right _ _)


end TameLine
end CatLib.Frobenius.Gln
