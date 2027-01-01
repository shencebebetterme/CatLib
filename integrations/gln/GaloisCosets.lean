/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:24:35 +08:00
-/
import integrations.gln.GaloisDegree
import CatLib.FusionCategory.Frobenius.GeometricCosets

/-! # Specialization to finite quotients of the geometric group

Choose an arithmetic test with enough degree control for the desired
geometric quotient. Chebotarev supplies a point lifting the prescribed
coset. Its degree is a multiple of the exponent of the quotient.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open GeometricIndexFinite PadicSections.G.PurityGeneralLinear HE HR FunctionFieldLFunctionRoots

variable {Q k K : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [T2Space Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
  {φ : Q ≃ₜ* Q} (U : ArithmeticAction φ) [Field k] [Field K] [Finite k] [Algebra k K]
  {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Field k] [Finite k] [Algebra k K] [Fact p.Prime] [CharP k p] in
theorem powers_geometric (a : GK K)
    (ha : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k) (g : GK K) (n : ℕ)
    (hg : ∀ x ∈ kSet (K := K) p, g x = x ^ ((Nat.card k)^n)) :
    g * (a^n)⁻¹ ∈ GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) := by
  have e (m : ℕ) (x) (hx : x ∈ kSet (K := K) p) :
      (a^m) x = x ^ ((Nat.card k)^m) := by
    induction m with
    | zero => rw [pow_zero,pow_zero,pow_one]; rfl
    | succ m ih =>
      rw [pow_succ']
      change a ((a^m) x) = _
      rw [ih,map_pow,ha x hx,← pow_mul,pow_succ']
  have u : (a^n)⁻¹ * g ∈ GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) := by
    refine ⟨Subgroup.mem_top _,?_⟩
    rintro ⟨x,hx⟩
    change (a^n)⁻¹ (g x) = x
    rw [hg x hx,← e n x hx]
    exact (a^n).symm_apply_apply x
  have m := conj_mem_geometricSubgroup u (Subgroup.mem_top (a^n * ((a^n)⁻¹*g) * (a^n)⁻¹))
  rwa [mul_inv_cancel_left] at m

omit [IsTopologicalGroup Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem kernel_cosets {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [CompactSpace A] [TotallyDisconnectedSpace A]
    {i : Q →* A} (R : NormalInclusion i) (d : A →* ProInt) (cd : Continuous d)
    (ker : d.ker = i.range) (global : B.IsFunField k K)
    (a : GK K) (ha : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (N : OpenNormalSubgroup Q) :
    ∃ M : OpenNormalSubgroup A, ∀ v : GK K →* A, Continuous v →
      Degrees k p (d.comp v) → FullMod M v →
      ∃ s : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) →* Q,
        Continuous s ∧ (∀ g, v g.val = i (s g)) ∧ FullMod N s := by
  obtain ⟨M,test⟩ := R.degree_test d cd (by
    intro x
    rw [← MonoidHom.mem_ker,ker]
    exact ⟨x,rfl⟩) N
  refine ⟨M,?_⟩
  intro v c degrees full
  let Γ := GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))
  let b : Γ →* i.range := (v.comp Γ.subtype).codRestrict _ (by
    rintro ⟨g,m⟩
    rw [← ker]
    change d (v g) = 1
    have z := degrees g 0 (by
      intro x hx
      rw [pow_zero,pow_one]
      exact m.2 ⟨x,hx⟩)
    rwa [pow_zero] at z)
  let e := MonoidHom.ofInjective R.injective
  let s := e.symm.toMonoidHom.comp b
  have eq (x : Γ) : v x.val = i (s x) :=
    congrArg Subtype.val (e.apply_symm_apply (b x)).symm
  have u : Continuous s := by
    apply (R.continuous.isClosedEmbedding R.injective).isInducing.continuous_iff.mpr
    rw [show i ∘ s = v ∘ Γ.subtype from funext fun x => (eq x).symm]
    exact c.comp continuous_subtype_val
  have d : Dense {g : GK K | ∃ n : ℕ, ∀ x ∈ kSet (K := K) p, g x = x ^ ((Nat.card k)^n)} :=
    dense_setOf_of_forall_frobAt global _ (finite_empty : (∅ : Set (P k K)).Finite)
      fun _ _ _ h _ m => ⟨_,constants_at global h m⟩
  refine ⟨s,u,eq,?_⟩
  intro x
  obtain ⟨b,hb⟩ := full (i x)
  obtain ⟨g,m,n,pw⟩ := d.inter_open_nonempty {g | (i x)⁻¹ * v g ∈ M}
    (M.isOpen.preimage (continuous_const.mul c)) ⟨b,hb⟩
  let y : Γ := ⟨_,powers_geometric a ha g n pw⟩
  refine ⟨y,test x (v g) (v a) n m (degrees g n pw) _ ?_⟩
  rw [← eq]
  change v (g * (a^n)⁻¹) = _
  rw [map_mul,map_inv,map_pow]

theorem geometric_cosets (global : B.IsFunField k K)
    (a : GK K) (ha : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (N : OpenNormalSubgroup Q) :
    ∃ M : OpenNormalSubgroup U.Total, ∀ v : GK K →* U.Total, Continuous v →
      Degrees k p (U.right.comp v) → FullMod M v →
      ∃ s : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) →* Q,
        Continuous s ∧ (∀ g, v g.val = U.embed (s g)) ∧ FullMod N s := by
  exact kernel_cosets U.inclusion U.right U.continuous_right U.ker_right global a ha N

open Lean in
run_cmd do
  for name in [``kernel_cosets, ``geometric_cosets] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
