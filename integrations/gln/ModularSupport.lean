/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:18:42 +08:00
-/
import integrations.gln.ModularRepresentatives

/-! # Finite support in each degree, including modular coefficients

The degree vector of a nonvanishing double coset has bounded gaps.
The two geometric finiteness bounds and unipotent approximation are
independent of the values of the form. Only the argument killing a
large gap has to work over the new coefficient field.

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). The relevant GLN sources are
- `AnabelianGeometry/Foundations/AutomorphicForms/CuspFormsGLn/FiniteSupport.lean`
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open B2 ConstantExtensionBaseChange
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem support {ka K E : Type} [Field ka] [Field K] [Algebra ka K] [Field E] [Finite ka]
    (hK : B.IsFunField ka K) (qne : (Nat.card ka : E) ≠ 0) (k : ℕ) (N : B.HDiv ka K) (d : ℤ) :
    {x : Cls N k | IsAdelicFamily (Quot.out x) ∧ IsDeg (Quot.out x) d ∧
      ∃ φ : Fam ka K k → E, IsCuspFormWithoutCentralCharacter N φ ∧ φ (Quot.out x) ≠ 0}.Finite := by
  obtain ⟨gen,K₀,om,ψ,hF⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) hK
  rcases k with _ | k
  · have : Subsingleton (Cls N 0) := by unfold Cls; infer_instance
    exact Set.toFinite _
  by_cases hN : 0 ≤ N
  swap
  · exact Set.finite_empty.subset fun c ⟨_, _, φ, h, _⟩ => hN h.1
  obtain ⟨ga, gc, gN⟩ := adelic_group_properties_holds ka K ℂ gen K₀ om ψ (k + 1) hF
  have hJ := (gN N hN).1
  have tr := @exists_triangular_degrees_mul ka K _ _ _ (k + 1) N
    (fun γ => ((adelic_group_properties_holds ka K ℂ gen K₀ om ψ 1 hF).2.1 γ).2)
    (fun γ => (gc γ).1) fun h => (hJ h).1
  obtain ⟨c, hc⟩ := U2H_T2 ka K ℂ gen K₀ om ψ k hF
  choose t ht using hF.2.2.2.2.1.2.2.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun q => B.Voc_unif_ne_zero V (ht V) (by simp [q])
  let m : DoubleCosetMass.DoubleCosetQuotient₃
        (cG ka (⨅ j, MaximalParabolicSubgroup₂ (k + 1) j K))
        (AdelicCongruenceSubgroup (k + 1) N) → Cls N (k + 1) :=
      Quot.map id (by
    rintro a b ⟨γ, p, h, q, rfl⟩
    obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 p
    exact ⟨γ, h, (hJ h).1 q, rfl⟩)
  refine (((finite_degree_vectors_of_gap_bounds c (2 * gen - 2 + N.deg) d).biUnion fun e _ =>
    U2H_T3 ka K ℂ gen K₀ om ψ (k + 1) hF N e hN).image m).subset ?_
  rintro x ⟨x1, x2, φ, x3, x4⟩
  obtain ⟨γ, D, hD, hR⟩ := hc _ x1
  refine ⟨Quot.mk _ (cst γ * x.out),
    Set.mem_biUnion (x := fun i => (D i).deg) ⟨hR, fun j p q => ?_, ?_⟩ ?_, ?_⟩
  · by_contra! r
    rw [← x3.2.1 _ x1 γ] at x4
    generalize cst γ * x.out = g at *
    exact x4 (vanishing hK qne x3 hD.1 p q
      ((unipotent_approximation_holds ka K ℂ gen K₀ om ψ (k + 1) hF g g D D N j hD hD).1
        (fun a b p q => by
          rw [divisor_deg_sub₁₁,divisor_deg_sub₁₁]
          linarith [r a b p q]) hN))
  · have a1 := ((iwasawa_type_holds ka K ℂ gen K₀ om ψ (k + 1) hF _ hD.1).2 D pi ht).2 hD
    have a2 := isDeg_mul_add₂ (gc γ).2 x2
    simpa [hd, Nat.lt_succ_iff, Fin.is_le] using (ga _ _ hD.1 hD.1).2.1.unique a1 a2
  · let L : DoubleCosetMass.DoubleCosetQuotient₃
        (cG ka (⨅ j, MaximalParabolicSubgroup₂ (k + 1) j K))
        (AdelicCongruenceSubgroup (k + 1) N) → Prop :=
      Quot.lift (fun g => ∃ D', Tri g D' ∧ ∀ i, (D' i).deg = (D i).deg) (by
        rintro a b ⟨γ, p, h, q, rfl⟩
        refine propext ⟨tr _ p q, fun H => ?_⟩
        simpa [mul_assoc] using tr _ (inv_mem p) (inv_mem q) H)
    have : L (Quot.mk _ (cst γ * x.out)) := ⟨D, hD, fun _ => rfl⟩
    rw [← Quot.out_eq (Quot.mk _ (cst γ * x.out))] at this
    exact this
  · exact (Quot.sound ⟨γ, 1, (hJ 1).1 (one_mem _), (mul_one _).symm⟩).symm.trans (Quot.out_eq x)

open Lean in
run_cmd do
  for name in [``Modular.support] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
