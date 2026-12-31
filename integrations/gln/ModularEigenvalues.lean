/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:21:13 +08:00
-/
import integrations.gln.ModularValues

/-! # Cusp eigenvalues in arbitrary coefficient fields

The double coset sum preserves the ℤ-span of the finitely many values
of a nonzero eigenform. This proves integrality of all its unnormalized
Hecke eigenvalues. Only the first operator is needed for trace tests.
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

open Cv.WhittakerUnfolding FunctionFieldLFunctionRoots

/-- A single local operator in GLN's normalization before dividing out
the factor involving the order of the residue field. -/
def HeckeAt (φ : Fam k K n → E) (v : P k K) (d : ℕ) (a : E) : Prop :=
  ∀ t, B.IsUnif v t → ∀ g, IsAdelicFamily g →
    ∑ᶠ (c : GL (Fin n) K ⧸ Kx n v)
      (_ : (∀ i j, (Quotient.out c).val i j ∈ v.1) ∧
        v.1.valuation (Quotient.out c).val.det = v.1.valuation t ^ d),
      φ (g * Pi.mulSingle v (Quotient.out c)) = a * φ g

private theorem finsum_in {I : Sort*} (M : Submodule ℤ E)
    {f : I → E} (h : ∀ i, f i ∈ M) : (∑ᶠ i, f i) ∈ M := by
  rw [finsum_def']
  split
  · exact M.sum_mem fun i _ => h i.down
  · exact M.zero_mem

theorem hecke_integral [Finite k] (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (npos : 0 < n) (h : IsFiniteOrderCuspForm N φ)
    (nz : ∃ g, IsAdelicFamily g ∧ φ g ≠ 0)
    {v : P k K} {d : ℕ} {a : E} (e : HeckeAt φ v d a) :
    IsIntegral ℤ a := by
  let W := Submodule.span ℤ (φ '' {g | IsAdelicFamily g})
  have mem (g) (hg : IsAdelicFamily g) : φ g ∈ W := Submodule.subset_span ⟨g,hg,rfl⟩
  obtain ⟨g,hg,b⟩ := nz
  obtain ⟨t,ht⟩ := (base_holds k K hK).1 v
  refine isIntegral_of_smul_mem_submodule W (W.ne_bot_iff.mpr ⟨_,mem g hg,b⟩)
    (Submodule.fg_span (values hK q npos h)) a ?_
  intro y hy
  change a * y ∈ W
  induction hy using Submodule.span_induction with
  | mem y u =>
    obtain ⟨x,hx,rfl⟩ := u
    rw [← e _ ht _ hx]
    exact finsum_in W fun _ => finsum_in W fun _ => mem _ (ad_mul hx (ad_single _ _))
  | zero => rw [mul_zero]; exact W.zero_mem
  | add x y _ _ p r => rw [mul_add]; exact W.add_mem p r
  | smul c x _ p => rw [mul_smul_comm]; exact W.smul_mem _ p

theorem coefficients [Finite k] (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (npos : 0 < n) (h : IsFiniteOrderCuspForm N φ)
    (nz : ∃ g, IsAdelicFamily g ∧ φ g ≠ 0)
    {v : P k K} {sq : E} {A : Multiset E} (e : EigAt sq φ v A) (d : ℕ) :
    IsIntegral ℤ (sq ^ ((n - 1) * v.deg * d) * hC A d) :=
  hecke_integral hK q npos h nz (v := v) (d := d) (e.2 d)

/-- The first normalized eigenvalue is algebraic over the prime field
when the residue cardinality is nonzero in the coefficient field. -/
theorem trace_integral [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) E]
    (hK : B.IsFunField k K) (q : (Nat.card k : E) ≠ 0)
    (npos : 0 < n) (h : IsFiniteOrderCuspForm N φ)
    (nz : ∃ g, IsAdelicFamily g ∧ φ g ≠ 0)
    {v : P k K} {sq a : E} (s : sq ^ 2 = Nat.card k)
    (e : HeckeAt φ v 1 (sq ^ ((n - 1) * v.deg) * a)) :
    IsIntegral (ZMod ℓ) a := by
  have sqne : sq ≠ 0 := fun j => q (by rw [← s,j]; simp)
  have u : IsIntegral (ZMod ℓ) sq := IsIntegral.of_pow (by decide : 0 < 2)
    (s.symm ▸ isIntegral_natCast _)
  have p := ((u.pow ((n-1) * v.deg)).inv).mul
    ((hecke_integral hK q npos h nz e).tower_top)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ sqne)] at p

open Lean in
run_cmd do
  for name in [``Modular.hecke_integral, ``Modular.coefficients, ``Modular.trace_integral] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
