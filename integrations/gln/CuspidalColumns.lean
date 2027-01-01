/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:13:25 +08:00
-/
import integrations.gln.BlockHecke

/-! # Degree-uniform column bounds for arbitrary families of cusp forms

At each fixed input degree the same translation works for the entire
family. We only use finite support on a bounded interval of degrees.
No restriction on the central character is imposed.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]


theorem central_shift {z : Fam k K n} (az : IsAdelicFamily z)
    (cen : ∀ x, z * x = x * z) (h : IsCuspFormWithoutCentralCharacter N φ) :
    IsCuspFormWithoutCentralCharacter N (fun x => φ (z * x)) := by
  refine ⟨h.1,fun g hg γ => ?_,fun g u hg hu => ?_,fun j p l g hg => ?_⟩
  · simp only
    rw [← mul_assoc,cen,mul_assoc,h.2.1 _ (ad_mul az hg)]
  · simpa only [mul_assoc] using h.2.2.1 _ u (ad_mul az hg) hu
  obtain ⟨D,w⟩ := h.2.2.2 j p l _ (ad_mul az hg)
  refine ⟨D,fun R r U u ν e => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl ?_) (w R r U u ν e)
  intro x _
  simp only
  rw [← mul_assoc,cen,mul_assoc]

variable [Finite k] (f : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0) {I : Type}

include f q in
theorem cusp_columns (pos : 0 < n) (A : I → Fam k K n → E)
    (h : ∀ i, IsCuspFormWithoutCentralCharacter N (A i)) :
    ∃ b : ℕ, ∀ d : ℤ, ∃ S : Finset (I → E), S.card ≤ b ∧
      ∀ x, IsAdelicFamily x → IsDeg x d → (fun i => A i x) ∈ Submodule.span E (S : Set (I → E)) := by
  have hb := base_holds k K f
  have he := equivalence_adelic_doubleCoset (k := n) (mem_congruenceSubgroup_iff_level N)
  obtain ⟨v⟩ := nonempty_places_of_isFunField f hb
  obtain ⟨t,ht⟩ := hb.1 v
  let a := Units.mk0 t (ne_zero_of_isUniformizer ht)
  let L : ℤ := (n : ℤ) * v.deg
  have hl : 0 < L := by
    have hv : 0 < v.deg := one_le_place_degree inferInstance f v
    unfold L
    positivity
  have fin := (finite_Ico 0 L).biUnion fun d _ => Modular.support f q n N d
  refine ⟨fin.toFinset.card,fun d => ?_⟩
  let m := -(d / L)
  let z : Fam k K n := CentralElementAtPlace v a m
  let r : Fam k K n := CentralElementAtPlace v a (-m)
  let F (i) (x : Fam k K n) := A i (r * x)
  have hs (i) : IsCuspFormWithoutCentralCharacter N (F i) :=
    central_shift (isAdelicFamily_centralElementAtPlace v a (-m))
      (fun x => centralElementAtPlace_mul_comm _ _ _ x) (h i)
  let ψ (c : Cls N n) (i) := F i c.out
  refine ⟨fin.toFinset.image ψ,Finset.card_image_le,fun g hg hd => ?_⟩
  by_cases t : ∀ i, A i g = 0
  · rw [show (fun i => A i g) = 0 from funext t]
    exact Submodule.zero_mem _
  push Not at t
  obtain ⟨j,nz⟩ := t
  have az := ad_mul (isAdelicFamily_centralElementAtPlace v a m) hg
  have dz : IsDeg (z*g) (d%L) := by
    rw [show d%L = m * n * v.deg + d by rw [Int.emod_def]; unfold m L; ring]
    exact isDeg_mul_add₂ (isDeg_centralElementAtPlace v a ht m) hd
  let c : Cls N n := Quot.mk _ (z*g)
  have t' : ∃ γ u, IsInPrincipalCongruenceLevel N u ∧ c.out = cst γ * (z*g) * u :=
    he.symm (he.eqvGen_iff.mp (Quot.eqvGen_exact (Quot.out_eq c)))
  obtain ⟨γ,u,hu,e⟩ := t'
  obtain ⟨ag,dg⟩ := isAdelicFamily_const_and_isDeg_zero hb γ
  have val (i) : F i c.out = A i g := by
    rw [e,(hs i).2.2.1 _ _ (ad_mul ag az) hu,(hs i).2.1 _ az γ]
    unfold F r
    rw [← mul_assoc,centralElementAtPlace_add,neg_add_cancel,centralElementAtPlace_zero,one_mul]
  apply Submodule.subset_span
  refine Finset.mem_image.mpr ⟨c,fin.mem_toFinset.mpr ?_,funext val⟩
  refine mem_iUnion₂.mpr ⟨d%L,⟨Int.emod_nonneg _ hl.ne',Int.emod_lt_of_pos _ hl⟩,
    ?_,?_,F j,hs j,(val j).trans_ne nz⟩
  · rw [e]
    exact ad_mul (ad_mul ag az) (isAdelicFamily_of_mem_level hu)
  · rw [e]
    simpa using isDeg_mul_add₂ (isDeg_mul_add₂ dg dz) (isDeg_zero_of_kn hu)



def spherical (π : P k K → Kˣ) (v : P k K) (A : Fam k K n → E) : Fam k K n → E :=
  IntegralCosetSum v (π v) 1 A

def tested (π : P k K → Kˣ) (N : B.HDiv k K) (A : I → Fam k K n → E) : Prop :=
  ∃ p : Probe E (Fam k K n) IsAdelicFamily,
    p.Detects (fun v : P k K => v.deg) (fun v => N v = 0) A (spherical π)

include f q in
theorem tested_cusp [Fintype E] {π : P k K → Kˣ} (hπ : ∀ v, B.IsUnif v (π v : K))
    (pos : 0 < n) {A : I → Fam k K n → E}
    (h : ∀ i, IsCuspFormWithoutCentralCharacter N (A i))
    (nz : ∃ i g, IsAdelicFamily g ∧ A i g ≠ 0) : tested π N A := by
  obtain ⟨i,g,hg,a⟩ := nz
  obtain ⟨b,w⟩ := cusp_columns f q pos A h
  obtain ⟨gen,K₀,om,ψ,fr⟩ := exists_isGlobalCharacterFrame₂ (Om := ℂ) f
  obtain ⟨d,dg⟩ := ((adelic_group_properties_holds k K ℂ gen K₀ om ψ n fr).1 g g hg hg).2.1.exists
  refine ⟨Probe.point g hg,⟨i,a⟩,ColumnBound.of_span (b := b) (fun m => ?_)⟩
  obtain ⟨S,r,mem⟩ := w (d + m)
  refine ⟨S,r,fun v _ e => ?_⟩
  obtain ⟨D,_,z,u,p⟩ := hecke_translates f (hπ v) n 1
  have eq : (Probe.point g hg).rows A (spherical π) v =
      ∑ j, (fun i => A i (g * z j)) := by
    funext i
    rw [Finset.sum_apply]
    exact p E (A i) _
  rw [eq]
  apply Submodule.sum_mem
  intro j _
  apply mem _ (ad_mul hg (u j).1)
  simpa only [e,Nat.cast_one,one_mul] using isDeg_mul_add₂ dg (u j).2

end Modular

open Lean in
run_cmd do
  for name in [``Modular.central_shift, ``Modular.cusp_columns, ``Modular.tested_cusp] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
