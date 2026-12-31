/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:55:35 +08:00
-/
import integrations.gln.FixedAnchor

/-! # Trace congruence from fixed integral parameters -/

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

variable {U : Type} {u : Ultrafilter U} (T : System t D π κ ι ρ S r)
local notation "Ω" => Germ (u : Filter U) (AlgebraicClosure k)
local notation "pr" => Germ.coeRingHom (R := AlgebraicClosure k) (u : Filter U)

include T in
theorem System.compare_limit (b : ∃ d, Nonempty (Point D t d)) (pos : 0 < δ)
    (d : U → ℕ+) (a : U → J → AlgebraicClosure k) (g : U → M.G)
    (point : ∀ i, Residual M D (d i) (a i) (g i))
    (L : Subfield Ω) (cl : IsAlgClosed L)
    (base : ∀ z : k, constGerm u (algebraMap k K₀ z) ∈ L)
    (mx : ∀ j, pr (fun i => a i j) ∈ L)
    (fix : ∀ x ∈ L, Evaluation.lift
      (fun i => (arithmetic k ^ (d i).val).toRingEquiv.toRingHom) x = x) :
    ∀ᶠ i in (u : Filter U), dist (ι (character ρ (π (g i))⁻¹)) (ι (character ρ 1)) ≤ δ := by
  obtain ⟨e,⟨z⟩⟩ := b
  have c := constants_mem L cl base
  obtain ⟨n,ind⟩ := index_exists V ι T.bounded pos
  obtain ⟨y,l,ny,anchor⟩ := T.anchor z pos
  have div := divides_eventually t L c d fix l
  have : CharP K₀ t := charP_of_injective_algebraMap (algebraMap k _).injective t
  have rdy := ready_segment (x := a) (y := fun _ => y) (p := t)
    L cl c fix (algebraMap k K₀) D mx (fun j => c (y j))
    (.of_forall fun i => (point i).1) (.of_forall fun _ => ny) n (sampleBound t n)
  filter_upwards [div,rdy] with i hi h
  obtain ⟨w,hw,e⟩ := anchor (d i) hi
  exact (IsUltrametricDist.dist_triangle_max _ _ _).trans
    (max_le (T.pair ind (point i) hw h) e)


end TameLine
end CatLib.Frobenius.Gln
