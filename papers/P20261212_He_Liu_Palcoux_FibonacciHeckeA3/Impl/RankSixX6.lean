/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Categorical
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # The rank-six step for 𝟙 ⊕ X₆ in Theorem 4.3

An alternative to the two Gram factorizations in Corollary 4.2.
Write `Fᵢ` for the free-module rows. The common summand in the four
two-term rows has multiplicity vector `w = (F₁ + F₂ + F₃ + F₄ - F₅)/3`.
The key point is to prove its integrality without assuming that summand
exists. Since `F₆ = F₀ + F₃ + F₄ + F₅`, the numerator agrees modulo three
with the constant coefficient of the carrier dimension. The dimension
of the internal end forces this coefficient to vanish modulo three.
-/

@[expose] public section
namespace CatLib.MoritaClassification.RankSixX6
open Matrix
open scoped Classical

/-- Right multiplication by `X₆`. Row `i` contains the coefficients of `Xᵢ ⊗ X₆`.
Data from He, Liu and Palcoux,
[certificates/candidate.json](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/certificates/candidate.json). -/
def rightX6 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0,0,0,0,0,0,1;
     0,1,1,1,1,2,4;
     0,1,1,1,1,2,4;
     0,1,1,1,1,2,5;
     0,1,1,1,1,2,5;
     0,2,2,2,2,4,9;
     1,4,4,5,5,9,19]

/-- The Gram matrix of the seven free modules on the labeled simples. -/
def gram : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (rightX6 j i : ℤ)

-- The rows are three times the regular module, w, and the four differences Fᵢ - w.
-- For w use the equivalent numerator F₀ + F₁ + F₂ + 2F₃ + 2F₄ - F₆.
private def extraction : Matrix (Fin 6) (Fin 7) ℤ :=
  !![3,0,0,0,0,0,0;
     1,1,1,2,2,0,-1;
     -1,2,-1,-2,-2,0,1;
     -1,-1,2,-2,-2,0,1;
     -1,-1,-1,1,-2,0,1;
     -1,-1,-1,-2,1,0,1]

private def assembly : Matrix (Fin 7) (Fin 6) ℤ :=
  !![1,0,0,0,0,0;
     0,1,1,0,0,0;
     0,1,0,1,0,0;
     0,1,0,0,1,0;
     0,1,0,0,0,1;
     0,1,1,1,1,1;
     1,3,1,1,2,2]

private theorem extracted_gram : extraction * gram * extractionᵀ =
    (9 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  revert i j
  decide +kernel

private theorem spans : (assembly * extraction - (3 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) *
    gram = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.zero_apply, smul_eq_mul]
  revert i j
  decide +kernel

private theorem thirds (f : Fin 7 → ℤ) (h : 3 ∣ ∑ i, f i * (Row.r2.a i : ℤ)) (i : Fin 6) :
    3 ∣ ∑ j, extraction i j * f j := by
  simp [Fin.sum_univ_succ, Row.a] at h
  fin_cases i <;> simp [Fin.sum_univ_succ, extraction] <;> omega

/-- A dominant Gram factor with constant dimension coefficients divisible by
three has exactly six columns. Its rows integrally span three times each
coordinate vector. -/
theorem card_and_span {ι : Type*} [Fintype ι] (F : Matrix (Fin 7) ι ℤ)
    (h : F * Fᵀ = gram) (dom : ∀ j, ∃ i, F i j ≠ 0)
    (dvd : ∀ j, 3 ∣ ∑ i, F i j * (Row.r2.a i : ℤ)) :
    Fintype.card ι = 6 ∧ ∀ j, ∃ c : Fin 7 → ℤ, ∀ l,
      ∑ i, c i * F i l = if j = l then 3 else 0 := by
  have decomp (i : Fin 6) (j : ι) : ∃ t : ℤ, (extraction * F) i j = 3 * t :=
    thirds (fun k => F k j) (dvd j) i
  choose row hr using decomp
  let E : Matrix (Fin 6) ι ℤ := Matrix.of row
  have de : extraction * F = (3 : ℤ) • E := Matrix.ext hr
  have orth : E * Eᵀ = 1 := by
    have eq : (9 : ℤ) • (E * Eᵀ) = (9 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
      calc
        _ = ((3 : ℤ) • E) * ((3 : ℤ) • E)ᵀ := by
          rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          norm_num
        _ = extraction * (F * Fᵀ) * extractionᵀ := by
          rw [← de]; simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [h, extracted_gram]
    ext i j
    have m := congrArg (fun M => M i j) eq
    simp only [Matrix.smul_apply, smul_eq_mul] at m
    omega
  have reconstruct : assembly * E = F := by
    let D := assembly * extraction - (3 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)
    have annihilate : D * F * (D * F)ᵀ = 0 := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D F, h, show D * gram = 0 from spans,
        Matrix.zero_mul]
    have z : D * F = 0 := by
      ext i j
      exact congr_fun (dotProduct_self_eq_zero.mp
        (show (D * F) i ⬝ᵥ (D * F) i = 0 from congrArg (fun M => M i i) annihilate)) j
    unfold D at z
    rw [Matrix.sub_mul, Matrix.mul_assoc, de, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, sub_eq_zero] at z
    ext i j
    have m := congrArg (fun M => M i j) z
    simp only [Matrix.smul_apply, smul_eq_mul] at m
    omega
  have col (j : ι) : ∃ i, E i j ≠ 0 := by
    by_contra! hz
    obtain ⟨i,hi⟩ := dom j
    apply hi
    rw [← reconstruct, Matrix.mul_apply]
    simp [hz]
  have count := IntegralGram.card E 1 1
    (by rw [orth, transpose_one, Matrix.mul_one]) (Matrix.mul_one _) col
  refine ⟨count.trans (Fintype.card_fin _), fun j => ⟨(Eᵀ * extraction) j, fun l => ?_⟩⟩
  let eqv : Fin 6 ≃ ι := Fintype.equivOfCardEq count.symm
  have inv : Eᵀ * E = 1 := (Matrix.mul_eq_one_comm_of_equiv eqv).mp orth
  change ((Eᵀ * extraction) * F) j l = _
  rw [Matrix.mul_assoc, de, Matrix.mul_smul, inv, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

/-- Multiplicities of `𝟙 ⊕ X₆`. -/
def support (i : Fin 7) : ℕ := (if i = 0 then 1 else 0) + (if i = 6 then 1 else 0)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 7 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = rightX6 i j)
    (dims : Row.r2.Realizes e)
    (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank ℂ ((e i).rep ⟶ A.X) = support i)

include unit obj in
private theorem connected : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
  (Linear.homCongr ℂ unit.symm (Iso.refl A.X)).finrank_eq.trans (obj 0)

include unit fusion obj in
theorem free_gram (i j : Fin 7) :
    (Module.finrank ℂ ((e i).rep ⟶ (e j).rep ⊗ A.X) : ℤ) = gram i j := by
  let := SimpleClass.fintype ℂ C
  have hu : Module.finrank ℂ ((e i).rep ⟶ (e j).rep ⊗ (e 0).rep) = if i = j then 1 else 0 := by
    rw [(Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso (e j).rep unit ≪≫ ρ_ _)).finrank_eq,
      simpleClass_hom_finrank, e.injective.eq_iff]
    by_cases hij : i = j <;> simp [hij]
  have g := hom_finrank_map_eq_sum_simples ℂ (tensorLeft (e j).rep) (e i).rep A.X
  rw [← e.sum_comp] at g
  simp only [obj, support, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at g
  have h₆ : Module.finrank ℂ ((e i).rep ⟶ (e j).rep ⊗ (e 6).rep) = rightX6 j i := fusion j i
  simpa [gram, hu, h₆, apply_ite] using congrArg (Nat.cast : ℕ → ℤ) g

include sep in
/-- In a connected separable algebra presentation, the square of the
carrier dimension is the product of the algebra dimension with the
dimension of the internal end. -/
theorem carrier_square (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1)
    (Y : RightModules A.X) :
    ∃ H : C, fusionFPDim ℂ Y.A ^ 2 = fusionFPDim ℂ A.X * fusionFPDim ℂ H := by
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ (RightModules A.X)
  let := SimpleClass.fintype ℂ C
  let ss := RightModules.semisimple_of_fusion ℂ sep
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep conn
  let R := RightModules.regular A.X
  let : Simple R := RightModules.simple_regular_of_finrank_one ℂ A.X (ss _) conn
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of R⟩
  obtain ⟨d, ⟨hd, norm⟩, _⟩ := existsUnique_moduleFPDimension ℂ irr ss
  choose H r using fun Z : RightModules A.X => ModuleInternalHom.exists_rep (C := C) ℂ R Z
  let : (actionRight C R).Additive := Functor.additive_of_preserves_binary_products _
  have carrier (Z : RightModules A.X) : fusionFPDim ℂ Z.A = d R * d Z := by
    rw [← Frobenius.Local.internalHom_fpDim hd irr ss norm (fun Z => (r Z).some) Z,
      fusionFPDim_sum_simples, fusionFPDim_sum_simples]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(actingHomLinearEquiv ℂ (r Z).some i.rep).finrank_eq]
    exact congrArg (fun n : ℕ => (n : ℝ) * fusionFPDim ℂ i.rep)
      (LinearAdjunction.homEquiv ℂ (rightModuleMonad A.X).adj i.rep Z).finrank_eq
  obtain ⟨D,⟨hD⟩⟩ := ModuleInternalHom.exists_rep (C := C) ℂ Y Y
  refine ⟨D, ?_⟩
  have base : fusionFPDim ℂ A.X = d R * d R := carrier R
  rw [carrier Y, base, Frobenius.Local.internalEnd_fpDim hd irr ss norm hD, mul_pow, ← sq]

include unit dims sep obj in
/-- The constant coefficient of every carrier dimension is divisible by
three, because its square is divisible by `9 + 12φ` in `ℤ[φ]`. -/
theorem carrier_dvd (Y : RightModules A.X) :
    3 ∣ ∑ i, Module.finrank ℂ ((e i).rep ⟶ Y.A) * Row.r2.a i := by
  let a (Z : C) := ∑ i, Module.finrank ℂ ((e i).rep ⟶ Z) * Row.r2.a i
  let b (Z : C) := ∑ i, Module.finrank ℂ ((e i).rep ⟶ Z) * Row.r2.b i
  have dim (Z : C) : fusionFPDim ℂ Z = (a Z : ℝ) + b Z * φ :=
    GoldenRatio.dimension_expansion e Row.r2.a Row.r2.b dims Z
  have base : fusionFPDim ℂ A.X = 9 + 12 * φ := by
    rw [dim]
    unfold a b
    simp only [obj]
    rw [show ∑ i, support i * Row.r2.a i = 9 by decide +kernel,
      show ∑ i, support i * Row.r2.b i = 12 by decide +kernel]
    norm_num
  obtain ⟨H,eq⟩ := carrier_square A sep (connected e unit A obj) Y
  rw [base, dim, dim] at eq
  have prod := GoldenRatio.coeff_nat
    (a := a Y.A ^ 2 + b Y.A ^ 2) (b := 2 * a Y.A * b Y.A + b Y.A ^ 2)
    (c := 9 * a H + 12 * b H) (d := 12 * a H + 21 * b H) (by
      push_cast
      linear_combination eq + (12 * (b H : ℝ) - (b Y.A : ℝ) ^ 2) * Real.goldenRatio_sq)
  have bd : 3 ∣ b Y.A := Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
    ((show ∀ i, 3 ∣ Row.r2.b i by decide +kernel) i) _
  have bs : 3 ∣ b Y.A ^ 2 := dvd_pow bd (by decide)
  have := prod.1
  exact Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ a Y.A ^ 2 by omega)

include unit fusion dims sep obj in
/-- Theorem 4.3. There are six simple right modules, and three times
any simple class is an integral combination of the seven free-module
classes. The displayed coefficients use free–forgetful adjunction. -/
theorem rank_and_span :
    Nat.card (SimpleClass (RightModules A.X)) = 6 ∧
    ∀ j : SimpleClass (RightModules A.X), ∃ c : Fin 7 → ℤ,
      ∀ l : SimpleClass (RightModules A.X),
        ∑ i, c i * (Module.finrank ℂ ((e i).rep ⟶ l.rep.A) : ℤ) =
          if j = l then 3 else 0 := by
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ (RightModules A.X)
  obtain ⟨F,hF,dom,carrier⟩ :=
    Actions.RankTen.gram_of_algebra_carrier ℂ e A sep (connected e unit A obj)
  have mat : F * Fᵀ = gram := Matrix.ext fun i j =>
    (hF i j).trans (free_gram e unit fusion A obj i j)
  have dvd (j : SimpleClass (RightModules A.X)) : 3 ∣ ∑ i, F i j * (Row.r2.a i : ℤ) := by
    simp_rw [carrier]
    exact_mod_cast carrier_dvd e unit dims A sep obj j.rep
  have result := card_and_span F mat dom dvd
  simp_rw [carrier] at result
  rw [Nat.card_eq_fintype_card]
  exact result

include unit fusion dims sep obj in
/-- Every separable multiplication on `𝟙 ⊕ X₆` gives a rank-six module category. -/
theorem rank_of_algebra : Nat.card (SimpleClass (RightModules A.X)) = 6 :=
  (rank_and_span e unit fusion dims A sep obj).1

private theorem cyclic_bound {J V : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] (m : Fin 7 → J → ℕ)
    (span : ∀ j : J, ∃ c : Fin 7 → ℤ, ∀ l,
      ∑ i, c i * (m i l : ℤ) = if j = l then 3 else 0)
    (p : (J → ℂ) →ₗ[ℂ] V) (surj : Function.Surjective p) (w : V)
    (line : ∀ i, p (fun j => (m i j : ℂ)) ∈ Submodule.span ℂ {w}) :
    Module.finrank ℂ V ≤ 1 := by
  let S := Submodule.span ℂ {w}
  have single (j : J) : p (Pi.single j (1 : ℂ)) ∈ S := by
    obtain ⟨c,hc⟩ := span j
    have sum : ∑ i, (c i : ℂ) • (fun l => (m i l : ℂ)) = (3 : ℂ) • Pi.single j (1 : ℂ) := by
      ext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simpa [apply_ite, eq_comm] using congrArg (Int.cast : ℤ → ℂ) (hc l)
    have h : (3 : ℂ) • p (Pi.single j (1 : ℂ)) ∈ S := by
      rw [← map_smul, ← sum, map_sum]
      exact S.sum_mem fun i _ => by rw [map_smul]; exact S.smul_mem _ (line i)
    simpa [inv_smul_smul₀ (show (3 : ℂ) ≠ 0 by norm_num)] using
      S.smul_mem (3 : ℂ)⁻¹ h
  apply finrank_le_one w
  intro y
  obtain ⟨x,rfl⟩ := surj y
  apply Submodule.mem_span_singleton.mp
  have sum : ∑ j, x j • Pi.single j (1 : ℂ) = x := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← sum, map_sum]
  exact S.sum_mem fun j _ => by rw [map_smul]; exact S.smul_mem _ (single j)

include unit fusion dims sep obj in
/-- Theorem 4.3, the label-3 multiplicity argument. The overlap identity
and a projection onto the label-3 multiplicity space are the external
inputs. Since label 3 acts through a character, all projected free classes
are multiples of the image `w` of the regular module. -/
theorem hecke_rank_eight {v : Fin 29 → ℕ} (h : IsFixed v)
    (transport : exceptionalRank v = Nat.card (SimpleClass (RightModules A.X)))
    (p : (SimpleClass (RightModules A.X) → ℂ) →ₗ[ℂ] (Fin (v 3) → ℂ))
    (surj : Function.Surjective p) (w : Fin (v 3) → ℂ)
    (line : ∀ i, p (fun j => (Module.finrank ℂ ((e i).rep ⟶ j.rep.A) : ℂ)) ∈
      Submodule.span ℂ {w}) :
    v = candidate 2 0 ∧ dualRank v = 8 ∧ heckeRank v = 8 := by
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ (RightModules A.X)
  obtain ⟨count,span⟩ := rank_and_span e unit fusion dims A sep obj
  have bound := cyclic_bound
    (fun i (j : SimpleClass (RightModules A.X)) => Module.finrank ℂ ((e i).rep ⟶ j.rep.A))
    span p surj w line
  exact h.of_exceptional_six_cyclic (transport.trans count) (by simpa using bound)

end

end CatLib.MoritaClassification.RankSixX6
