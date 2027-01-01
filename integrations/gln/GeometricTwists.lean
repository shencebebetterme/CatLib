/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:56:20 +08:00
-/
import integrations.gln.ClosedPointTraces
import CatLib.FusionCategory.Frobenius.Deformation.DegreeSamples

/-! # Common constant degree and period for geometric Chebotarev twists

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). The twist of Curves/ChebotarevTwist/Main.lean
can use an ordinary tensor product automorphism for elements fixing the
constant field. Its degree and period then work for all such elements.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open FunctionFieldChebotarev
open scoped TensorProduct
namespace Synchronous

variable {k E T : Type} [Field k] [Finite k] [Field E] [Algebra k E] [Field T] [Algebra E T]
    [Algebra k T] [IsScalarTower k E T] [FiniteDimensional E T]

private theorem finite_orbit {c L : Type} [Field c] [Field L] [Algebra c L]
    [Algebra.IsAlgebraic c L] (φ : L ≃ₐ[c] L) (x : L) :
    (range fun m : ℕ => (φ^m) x).Finite := by
  have h := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := c) x)
  apply ((minpoly c x).aroots L).toFinset.finite_toSet.subset
  rintro _ ⟨m,rfl⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
  refine ⟨h,?_⟩
  rw [← minpoly.algEquiv_eq (φ^m) x]
  exact minpoly.aeval _ _

private theorem tensor_orbit {c L : Type} [Field c] [Field L] [Algebra c L] [Algebra c T]
    [Algebra.IsAlgebraic c L] (φ : L ≃ₐ[c] L) (τ : T ≃ₐ[c] T)
    (σ : T ≃ₐ[E] T) (h : ∀ x, τ x = σ x) (x : L ⊗[c] T) :
    {y | ∃ m : ℕ, (⇑(Algebra.TensorProduct.congr φ τ))^[m] x = y}.Finite := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    apply ((finite_orbit φ a).image2 (fun x y => x ⊗ₜ[c] y)
      (finite_range (fun g : T ≃ₐ[E] T => g b))).subset
    rintro _ ⟨m,rfl⟩
    refine ⟨_,mem_range_self m,_,mem_range_self (σ^m),?_⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply',← ih,pow_succ',pow_succ',AlgEquiv.mul_apply,
        AlgEquiv.mul_apply,← h]
      rfl
  | add a b ha hb =>
    apply (ha.image2 (· + ·) hb).subset
    rintro _ ⟨m,rfl⟩
    refine ⟨_,⟨m,rfl⟩,_,⟨m,rfl⟩,?_⟩
    rw [← AlgEquiv.coe_pow,map_add]



/-- Both parameters of the twist can be fixed before the geometric
Frobenius class is chosen. -/
theorem geometric_twist (f : B.IsFunField k E) (σ : T ≃ₐ[E] T)
    (fixed : ∀ x : T, IsAlgebraic k x → σ x = x) :
    ∃ W : ConstantExtensionTwist k E T σ, W.a = finrank k (algebraicClosure k T) ∧
      W.o = Nat.card (T ≃ₐ[E] T) := by
  let c := algebraicClosure k T
  have : Finite c := ConstantFieldFinite.const_finite f.2.2
  let := Fintype.ofFinite c
  let L := AlgebraicClosure c
  have q : Fintype.card c = Nat.card k ^ finrank k c := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := k)]
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic c L
  let τ : T ≃ₐ[c] T := { σ.toRingEquiv with
    commutes' := fun x => fixed x.val (mem_algebraicClosure_iff.mp x.property) }
  let ψ := Algebra.TensorProduct.congr φ τ
  let inc : T →ₐ[c] L ⊗[c] T := Algebra.TensorProduct.includeRight
  have gen : Algebra.adjoin L (range inc) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show a ⊗ₜ[c] b = a • (1 ⊗ₜ[c] b : L ⊗[c] T) by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (mem_range_self (f := ⇑inc) b)) a
    | add _ _ h g => exact Subalgebra.add_mem _ h g
  have closed : ∀ x : T, IsAlgebraic c x → x ∈ range (algebraMap c T) :=
    fun x h => ⟨⟨x,mem_algebraicClosure_iff.mpr
      (isIntegral_trans (A := c) x h.isIntegral).isAlgebraic⟩,rfl⟩
  have field := ConstantTensorIsField.isField closed
  let FL : Field (L ⊗[c] T) :=
    { (Algebra.TensorProduct.instCommRing : CommRing (L ⊗[c] T)), field.toField with }
  have left (x : L) : ψ (x ⊗ₜ[c] 1) = φ x ⊗ₜ[c] 1 := by
    change φ x ⊗ₜ[c] τ 1 = _
    rw [map_one]
  have right (x : T) (m : ℕ) : (⇑ψ)^[m] (1 ⊗ₜ[c] x) = 1 ⊗ₜ[c] (σ^m) x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply',ih,pow_succ',AlgEquiv.mul_apply]
      change φ 1 ⊗ₜ[c] σ _ = _
      rw [map_one]
  refine ⟨{
    k := L
    L := L ⊗[c] T
    fL := FL
    akL := Algebra.TensorProduct.leftAlgebra
    aEL := inc.toRingHom.toAlgebra
    ac := inferInstance
    fun_field := ConstantExtensionFunctionField.funField f inc gen
    gen := gen
    ps := ⟨ψ.toRingEquiv,fun x => ⟨φ x,left x⟩,?_⟩
    o := Nat.card (T ≃ₐ[E] T)
    o_pos := Nat.card_pos
    a := finrank k c
    a_pos := finrank_pos
    frob := ?_
    orb := tensor_orbit φ τ σ (fun _ => rfl)
    res := ?_ },rfl,rfl⟩
  · intro x
    refine ⟨φ.symm x,?_⟩
    change ψ.symm (x ⊗ₜ[c] 1) = φ.symm x ⊗ₜ[c] 1
    apply ψ.injective
    rw [ψ.apply_symm_apply,left,φ.apply_symm_apply]
  · intro x
    rw [← q]
    exact left x
  · intro s hs x
    have hp : IsPeriodicPt σ (Nat.card (T ≃ₐ[E] T)) x := by
      rw [IsPeriodicPt,IsFixedPt,← AlgEquiv.coe_pow,pow_card_eq_one']
      rfl
    change (⇑ψ)^[s] (1 ⊗ₜ[c] x) = 1 ⊗ₜ[c] σ x
    rw [right,AlgEquiv.coe_pow,← hp.iterate_mod_apply s,hs,hp.iterate_mod_apply 1]
    rfl

end Synchronous

open Lean in
run_cmd do
  for name in [``Synchronous.geometric_twist] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
