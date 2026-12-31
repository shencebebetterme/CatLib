/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:56:37 +08:00
-/
import integrations.gln.TraceLimits
import integrations.gln.GenericPoint
import CatLib.FusionCategory.Frobenius.LimitTest

/-! # Limits of arithmetic Frobenius in the generic Galois group -/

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
    [IsIntegrallyClosed (MvPolynomial J k)]
    {π : (NormalExtension.generic (MvPolynomial J k)).G →* A} {D : MvPolynomial J k}
    {t p ℓ r n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}

open External.Companion.Evaluation Topology LocalSystemEquidistribution Valuations Geometric
local notation "K₀" => AlgebraicClosure k
local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "G₀" => FractionFieldGaloisGroup R₀
local notation "S₀" => LocalSystemEquidistribution.Ab R₀
variable {U : Type} {u : Ultrafilter U} (T : System t D π κ ι ρ S r)

include T in
theorem System.limit_at (b : ∃ d, Nonempty (Point D t d)) (pos : 0 < δ)
    (g : U → G₀) (l : Tendsto g (u : Filter U) (𝓝 1))
    (d : U → ℕ+) (atp : ∀ i, At k D (d i).val (g i)) :
    ∀ᶠ i in (u : Filter U),
      dist (ι (character ρ (π (restrictDeck R₀ (g i)))⁻¹)) (ι (character ρ 1)) ≤ δ := by
  unfold At at atp
  choose z nz hz using atp
  unfold Frb at hz
  choose y above act using hz
  let h : U → K₀ →+* K₀ := fun i => (arithmetic k ^ (d i).val).toRingEquiv.toRingHom
  have stationary (s : S₀) : ∀ᶠ i in (u : Filter U), h i (y i s) = y i s := by
    filter_upwards [l.eventually ((IsLocallyConstant.iff_eventually_eq _).mp
      (generic_locally_constant (K := FractionRing R₀) s.val) 1)] with i m
    change (arithmetic k ^ (d i).val) (y i s) = _
    rw [arithmetic_pow]
    exact (act i s s m).symm
  obtain ⟨L,cl,mem,fix⟩ := Evaluation.parameters (u := u) (h := h) y stationary
  let a := fun i j => z i (MvPolynomial.X j)
  have ev (i) : MvPolynomial.eval₂Hom (algebraMap k K₀) (a i) = (z i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_C]
      exact ((z i).commutes x).symm
    intro j
    simp [a]
  have pt (i) : Residual M₀ D (d i) (a i) (restrictDeck R₀ (g i)) := by
    refine ⟨by rw [ev]; exact nz i,(y i).comp (embed R₀).toRingHom,fun b => ?_,fun s => ?_⟩
    · rw [ev]
      change y i (embed R₀ (algebraMap R₀ (LiftRing R₀) b)) = z i b
      rw [(embed R₀).commutes,above]
    exact act i (embed R₀ s) (embed R₀ (restrictDeck R₀ (g i) • (show LiftRing R₀ from s))) (embed_action _ _).symm
  apply T.compare_limit b pos d a _ pt L cl _ _ fix
  · intro c
    have e := mem (algebraMap R₀ S₀ (algebraMap k R₀ c))
    simp_rw [above,AlgHom.commutes] at e
    exact e
  intro j
  have e := mem (algebraMap R₀ S₀ (MvPolynomial.X j))
  simp_rw [above] at e
  exact e

end TameLine
end CatLib.Frobenius.Gln
