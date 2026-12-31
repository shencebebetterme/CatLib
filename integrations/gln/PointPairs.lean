/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:53:24 +08:00
-/
import integrations.gln.SegmentCongruence

/-! # Comparing the traces of point lifts over one finite extension -/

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

def Residual (M : NormalExtension (MvPolynomial J k)) (D : MvPolynomial J k)
    (d : ℕ+) (x : J → AlgebraicClosure k) (g : M.G) : Prop :=
  MvPolynomial.eval₂Hom (algebraMap k K₀) x D ≠ 0 ∧
  ∃ u : M.S →+* K₀, (∀ a, u (algebraMap R₀ M.S a) =
    MvPolynomial.eval₂Hom (algebraMap k K₀) x a) ∧
    ∀ s, u (g • s) = u s ^ (Nat.card k ^ d.val)

variable (T : System t D π κ ι ρ S r)

omit [Finite J] in
include T in
theorem System.read_point (hx : Residual M D d x g) (i : Ext k t d →ₐ[k] AlgebraicClosure k) :
    ∃ a : J → Ext k t d, i ∘ a = x ∧ MvPolynomial.eval₂Hom (algebraMap k _) a D ≠ 0 ∧
      reading π ρ (MvPolynomial.eval₂Hom (algebraMap k _) a) = character ρ (π g)⁻¹ := by
  obtain ⟨nz,u,e,fr⟩ := hx
  have pt (j : J) : ∃ b, i b = x j := by
    apply Affine.finite_range i.toRingHom
    have xx : (MvPolynomial.eval₂Hom (algebraMap k K₀) x) (MvPolynomial.X j) = x j := by simp
    rw [FiniteField.natCard_extension,← xx,
      ← e,← fr,M.base]
  choose a ha using pt
  let z := MvPolynomial.eval₂Hom (algebraMap k (Ext k t d)) a
  have eq : i.toRingHom.comp z = MvPolynomial.eval₂Hom (algebraMap k K₀) x := by
    unfold z
    rw [map_eval,show i.toRingHom ∘ a = x from funext ha,
      show i.toRingHom.comp (algebraMap k _) = algebraMap k K₀ from RingHom.ext i.commutes]
  have m : z D ≠ 0 := fun bad => nz (by rw [← eq,RingHom.comp_apply,bad,map_zero])
  refine ⟨a,funext ha,m,?_⟩
  have c := T.un.frob_class (x := z) (m := 1) (b := g) m (M.atPoint z) i.toRingHom u
    (fun r => (e r).trans (RingHom.congr_fun eq.symm r)) (fun s => by
      rw [pow_one,FiniteField.natCard_extension,fr])
  rw [pow_one] at c
  exact (character_conj ρ c).symm

include T in
theorem System.pair (ind : Index V ι S δ n)
    (hx : Residual M D d x g) (hy : Residual M D d y h)
    (ready : Ready t n (sampleBound t n) (arithmetic k^d.val).toRingEquiv.toRingHom
      (segment (algebraMap k K₀) x y D)) :
    dist (ι (character ρ (π g)⁻¹)) (ι (character ρ (π h)⁻¹)) ≤ δ := by
  let E := Ext k t d
  let i : E →ₐ[k] K₀ := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k E K₀ := .of_algebraMap_eq (fun a => (i.commutes a).symm)
  have : Algebra.IsAlgebraic E K₀ := Algebra.IsAlgebraic.tower_top (K := k) E
  have : CharP E t := charP_of_injective_algebraMap (algebraMap k _).injective t
  have : CharP K₀ t := charP_of_injective_algebraMap (algebraMap k _).injective t
  obtain ⟨a,ha,na,ea⟩ := T.read_point hx i
  obtain ⟨b,hb,_,eb⟩ := T.read_point hy i
  rw [← ea,← eb]
  apply T.segment_bound (K := K₀) (φ := (arithmetic k^d.val).toRingEquiv) ind _ _ _ na
  · intro z
    rw [FiniteField.natCard_extension]
    exact arithmetic_pow d.val z
  rw [show (algebraMap E K₀).comp (algebraMap k _) = algebraMap k K₀ from
    RingHom.ext i.commutes,show algebraMap E K₀ ∘ a = x from ha,
    show algebraMap E K₀ ∘ b = y from hb]
  exact ready

end TameLine
end CatLib.Frobenius.Gln
