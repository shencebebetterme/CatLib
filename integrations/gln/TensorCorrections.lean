/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:28:47 +08:00
-/
import integrations.gln.PolynomialTerms

/-! # The same omitted factors for both twists -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G FunctionFieldLanglands
open HE HR ProductFormulaTraceTheory ProductFormulaPart05 Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {K : Type} [Field K] {l p d u : ℕ} [Fact l.Prime] {Λ : Type} [Ring Λ]
    {R : Type} [CommRing R] {S T : ValuationSubringSet K} {J : Set (GK K)}
    {W : MatrixValuedFunction (GK K) R u}

local notation "H₀" => (⊤ : Subgroup (GK K))
local notation "𝓞ₗ" => PadicAlgClosureIntegers₅ l
local notation "Places" => PlaceOrbitQuotient H₀

def tensorBlock (M : Matrix (Fin d) (Fin d) R) (N : Matrix (Fin u) (Fin u) R) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)

theorem tensor_span [Algebra 𝓞ₗ Λ] [Algebra 𝓞ₗ R]
    {π : H₀ →* Λ} {s : ClosureValuationSubring K} (hs : s ≠ ⊤)
    (hw : IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ J) W)
    (vanish : below s ∈ S → InertiaUnit s π)
    (ρ : Λ →ₐ[𝓞ₗ] Matrix (Fin d) (Fin d) R)
    (τ : Λ →ₐ[𝓞ₗ] Matrix (Fin (d*u)) (Fin (d*u)) R)
    (eq : ∀ g : H₀, τ (π g) = tensorBlock (ρ (π g)) (contra W g))
    {B : Λ} (m : B ∈ frobeniusSpan l p s π) (z : InertiaUnit s π → B = 0) :
    τ B = tensorBlock (ρ B) (contra W (fr p ⊤ s)) := by
  by_cases bs : below s ∈ S
  · simp [z (vanish bs),tensorBlock]
  have one (a : H₀) (ha : InertAt a.1 s) : W a.1⁻¹ = 1 :=
    hw.2.2 _ trivial (.inl ⟨s,⟨hs,bs⟩,InertiaFrobeniusProduct.inv ha⟩)
  clear z
  induction m using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,F,ha,hb,e,rfl⟩ := hx
    rw [← map_mul,← map_mul,eq]
    simp only [contra,Subgroup.coe_mul,_root_.mul_inv_rev,hw.1.2 _ (Subgroup.mem_top _)
      _ (Subgroup.mem_top _),one a ha,one b hb,e,mul_one,one_mul]
  | zero => simp [tensorBlock]
  | add x y _ _ hx hy =>
    rw [map_add,hx,hy,map_add]
    rw [tensorBlock,tensorBlock,tensorBlock,add_kronecker]
    rfl
  | smul a x _ hx =>
    rw [map_smul,hx,map_smul]
    simp [tensorBlock,Matrix.smul_kronecker,Matrix.submatrix_smul]

def correction (p : ℕ) (F : Finset Places)
    (B : Places → Matrix (Fin d) (Fin d) R) : R[X] :=
  ∏ o ∈ F, expand R (dg p ⊤ o.out) (B o).charpolyRev

def Equation (p : ℕ) (Z : ValuationSubringSet K)
    (M : MatrixValuedFunction (GK K) R d) (F : Finset Places)
    (B C' : Places → Matrix (Fin d) (Fin d) R) : Prop :=
  ∃ P Q, IsLFunctionQuotient p ⊤ Z (k1 M) P 1 ∧
    IsLFunctionQuotient p ⊤ Z (k1 (contra M)) Q 1 ∧ IsUnit Q.leadingCoeff ∧
    C Q.leadingCoeff * P * correction p F C' = dilate (p : R) Q.reverse * correction p F B

def JointEquation (p : ℕ) (T S : ValuationSubringSet K)
    (M : MatrixValuedFunction (GK K) R d) (W : MatrixValuedFunction (GK K) R u) : Prop :=
  ∃ (F : Finset Places) (B C' : Places → Matrix (Fin d) (Fin d) R),
    (∀ o, o ∈ F ↔ o.out ≠ ⊤ ∧ below o.out ∈ T) ∧
    Equation p (T ∪ S) M F B C' ∧
    Equation p (T ∪ S) (tn M W) F
      (fun o => tensorBlock (B o) (contra W (fr p ⊤ o.out)))
      (fun o => tensorBlock (C' o) (contra W (fr p ⊤ o.out)))

theorem restrict_product {F : Finset Places} {B : Places → Λ}
    (a : ∀ o ∈ F, o.out ≠ ⊤ ∧ below o.out ∈ T ∪ S)
    (z : ∀ o ∈ F, below o.out ∈ S → B o = 0)
    (ρ : Λ →+* Matrix (Fin d) (Fin d) R)
    {A : Places → Matrix (Fin d) (Fin d) R} (e : ∀ o ∈ F, ρ (B o) = A o) :
    localProduct p F ρ B = correction p (F.filter fun o => below o.out ∈ T) A := by
  unfold localProduct correction
  symm
  refine Eq.trans (Finset.prod_congr rfl fun o ho => ?_)
    (Finset.prod_subset (Finset.filter_subset _ F) fun o ho hno => ?_)
  · rw [e o (Finset.mem_filter.mp ho).1]
  · have b := (a o ho).2.resolve_left fun t => hno (Finset.mem_filter.mpr ⟨ho,t⟩)
    simp [z o ho b,Matrix.charpolyRev]

open Lean in
run_cmd do
  for name in [``tensor_span,``restrict_product] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
