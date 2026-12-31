/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:19:49 +08:00
-/
import integrations.gln.ModularSupport
import AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.DoubleCosetEquivalence

/-! # Finite range of a modular cusp form

At fixed degree the nonzero values occur in a finite set of double
cosets. Translating a single central uniformizer through powers of
the exponent reduces every degree to a fixed finite interval.

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). The relevant GLN sources are
- `AnabelianGeometry/Foundations/Adeles/ReductionTheory/Part01.lean`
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

theorem fixed_degree [Finite k] (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (h : IsCuspFormWithoutCentralCharacter N φ) (d : ℤ) :
    (φ '' {g | IsAdelicFamily g ∧ IsDeg g d}).Finite := by
  have hb := FunctionFieldLFunctionRoots.base_holds k K hK
  have he := equivalence_adelic_doubleCoset (k := n) (mem_congruenceSubgroup_iff_level N)
  refine (((Modular.support hK q n N d).image (φ ∘ Quot.out)).insert 0).subset ?_
  rintro _ ⟨g,⟨hg,hd⟩,rfl⟩
  by_cases z : φ g = 0
  · exact Or.inl z
  let c : Cls N n := Quot.mk _ g
  have t : ∃ γ u, IsInPrincipalCongruenceLevel N u ∧ c.out = cst γ * g * u :=
    he.symm (he.eqvGen_iff.mp (Quot.eqvGen_exact (Quot.out_eq c)))
  obtain ⟨γ,u,hu,e⟩ := t
  obtain ⟨a,b⟩ := isAdelicFamily_const_and_isDeg_zero hb γ
  have ax := ad_mul a hg
  have y : φ c.out = φ g := by
    rw [e,h.2.2.1 _ _ ax hu,h.2.1 _ hg γ]
  refine Or.inr ⟨c,⟨?_,?_,φ,h,y.trans_ne z⟩,y⟩
  · rw [e]
    exact ad_mul ax (isAdelicFamily_of_mem_level hu)
  · rw [e]
    simpa using isDeg_mul_add₂ (isDeg_mul_add₂ b hd) (isDeg_zero_of_kn hu)

private theorem central_power (v : P k K) (t : Kˣ) (m : ℤ) (M : ℕ) :
    (CentralElementAtPlace v t m : Fam k K n) ^ M = CentralElementAtPlace v t (m * M) := by
  induction M with
  | zero => simp [centralElementAtPlace_zero]
  | succ i ih => rw [pow_succ,ih,centralElementAtPlace_add,Nat.cast_succ,mul_add,mul_one]

theorem values [Finite k] (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (npos : 0 < n) (h : IsFiniteOrderCuspForm N φ) :
    (φ '' {g | IsAdelicFamily g}).Finite := by
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) hK
  have deg := (adelic_group_properties_holds k K ℂ gen K₀ om ψ n fr).1
  have hb := FunctionFieldLFunctionRoots.base_holds k K hK
  obtain ⟨v⟩ := nonempty_places_of_isFunField hK hb
  obtain ⟨t,ht⟩ := hb.1 v
  let a := Units.mk0 t (fun e => B.Voc_unif_ne_zero v ht (by simp [e]))
  obtain ⟨M,hm,u⟩ := h.2.2.2.1
  let L : ℤ := M * (n : ℤ) * v.deg
  have hl : 0 < L := by
    have hv : 0 < v.deg := one_le_place_degree inferInstance hK v
    unfold L
    positivity
  have f : IsCuspFormWithoutCentralCharacter N φ :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
  refine ((finite_Ico 0 L).biUnion fun d _ => fixed_degree hK q f d).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨d,hd⟩ := (deg g g hg hg).2.1.exists
  let m := -(d / L)
  have r := u g (CentralElementAtPlace v a m) hg (isAdelicFamily_centralElementAtPlace _ _ _)
    (Subgroup.mem_center_iff.mpr fun x => (centralElementAtPlace_mul_comm _ _ _ x).symm)
  rw [central_power] at r
  refine Set.mem_iUnion₂.mpr ⟨d % L,⟨Int.emod_nonneg _ hl.ne',Int.emod_lt_of_pos _ hl⟩,
    CentralElementAtPlace v a (m * M) * g,⟨ad_mul (isAdelicFamily_centralElementAtPlace _ _ _) hg,?_⟩,r⟩
  have b : d % L = m * M * n * v.deg + d := by
    rw [Int.emod_def]
    unfold m L
    ring
  rw [b]
  exact isDeg_mul_add₂ (isDeg_centralElementAtPlace v a ht _) hd

open Lean in
run_cmd do
  for name in [``Modular.fixed_degree, ``Modular.values] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
