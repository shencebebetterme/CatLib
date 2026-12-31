/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:17:48 +08:00
-/
import integrations.gln.ClosedPointTraces
import AnabelianGeometry.Foundations.Assembly.CuspFormsGLn.Part06
import AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.BiInvariance

/-! # Cusp averages with coefficients away from the residue characteristic

GLN uses its character frame over ℂ to do reduction theory. The
representatives are mapped bijectively onto an additive subgroup of a
finite k-vector space. Their cardinality is invertible over E whenever
the cardinality of k is. This makes the vanishing step independent of
the characteristic-zero Fourier transform.

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). The relevant GLN sources are
- `AnabelianGeometry/Foundations/HarmonicAnalysis/AdelicFourier/Part01.lean`
- `AnabelianGeometry/Foundations/AutomorphicForms/CuspFormsGLn/FiniteSupport.lean`
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open B2 ConstantExtensionBaseChange
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
  {N : B.HDiv k K} {φ : Fam k K n → E}

open Cv.WhittakerUnfolding

theorem representatives [Finite k] (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (D : B.HDiv k K) :
    ∃ R, FunctionFieldLFunctionRoots.IsRep D R ∧ (Fintype.card R : E) ≠ 0 := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) hK
  obtain ⟨R,t⟩ := exists_isRep_of_isGlobalCharacterFrame fr D
  have hW := fr.2.2.2.2.1
  have := (hW.1.1 (K₀ - D)).1
  have : Finite (B.LSp (K₀ - D)) := Module.finite_of_finite k
  let ph : PadicSections.K.RepartitionSpace k K →+ (B.LSp (K₀ - D) → k) :=
    { toFun := fun ξ a => om ((a : K) • ξ.1)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [smul_add] }
  have key (ξ ρ : PadicSections.K.RepartitionSpace k K) :
      (∃ f : K, ξ.1 - ρ.1 - PadicSections.K.PrincipalRepartition k f ∈
        PadicSections.K.RrA D) ↔ ph ξ = ph ρ := by
    rw [hW.2.2.2.2.2.2.1 D _ (Submodule.sub_mem _ ξ.2 ρ.2), funext_iff]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_sub, map_sub, sub_eq_zero,
      Subtype.forall, ph]
  let lift : R → PadicSections.K.RepartitionSpace k K := fun x => ⟨x.1,t.1 _ x.2⟩
  let e : R → ph.range := fun x => ⟨ph (lift x), lift x, rfl⟩
  have b : Bijective e := by
    constructor
    · intro x y r
      apply Subtype.ext
      exact (t.2 _ (lift x).2).unique ⟨x.2,(key (lift x) (lift x)).2 rfl⟩
        ⟨y.2,(key (lift x) (lift y)).2 (congrArg Subtype.val r)⟩
    · rintro ⟨_,a,rfl⟩
      obtain ⟨x,⟨hx,u⟩,_⟩ := t.2 _ a.2
      exact ⟨⟨x,hx⟩,Subtype.ext ((key a (lift ⟨x,hx⟩)).1 u).symm⟩
  have d := ph.range.card_addSubgroup_dvd_card
  rw [← Nat.card_congr (Equiv.ofBijective e b), Nat.card_fun, Nat.card_eq_fintype_card] at d
  refine ⟨R,t,fun r => ?_⟩
  have f := Nat.cast_dvd_cast (α := E) d
  rw [r,Nat.cast_pow,zero_dvd_iff] at f
  exact pow_ne_zero _ q f

/-- A full parabolic orbit on which the form is constant already forces
vanishing. The number of terms in its constant term sum is a unit. -/
theorem vanishing [Finite k] (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (h : IsCuspFormWithoutCentralCharacter N φ) {g : Fam k K n} (hg : IsAdelicFamily g)
    {j : ℕ} (p : 0 < j) (r : j < n)
    (uap : ∀ u : PlaceIndexedVector k K (Fin n × Fin n), AdV u →
      ∃ y, IsInPrincipalCongruenceLevel N (g⁻¹ * uj j (u - cV y) * g)) : φ g = 0 := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) hK
  have hc := (adelic_group_properties_holds k K ℂ gen K₀ om ψ n fr).2.1
  obtain ⟨D,t⟩ := h.2.2.2 j p r g hg
  obtain ⟨R,s,f⟩ := representatives hK q D
  have a := t D le_rfl R s (fun x => uj j (fun i => (x i).1)) (fun _ => un_uj_self _)
  have e (x : Fin n × Fin n → R) : φ (uj j (fun i => (x i).1) * g) = φ g := by
    let u : PlaceIndexedVector k K (Fin n × Fin n) := fun i => (x i).1
    obtain ⟨y,hy⟩ := uap u (fun i => s.1 _ (x i).2)
    have m : uj j u * g = uj j (cV y) * g * (g⁻¹ * uj j (u - cV y) * g) := by
      conv_lhs => rw [← add_sub_cancel (cV y) u, uj_add₂]
      group
    let γ := gl (Matrix.of fun a b : Fin n =>
      if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then y (a,b) else 0)
    change φ (uj j u * g) = φ g
    rw [m]
    exact (h.2.2.1 _ _ (ad_mul (hc γ).1 hg) hy).trans (h.2.1 _ hg γ)
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fun,nsmul_eq_mul,
    Nat.cast_pow] at a
  exact (mul_eq_zero.mp a).resolve_left (pow_ne_zero _ f)

open Lean in
run_cmd do
  for name in [``representatives, ``vanishing] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
