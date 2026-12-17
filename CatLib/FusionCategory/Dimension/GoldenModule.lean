/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:11:55 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GoldenRatio
public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.Frobenius.LocalInternalEnd

/-! # Rank-two module categories from simple dimensions

For a fusion category with simple dimensions `aᵢ + bᵢ φ` and a simple of
dimension `φ` or `1 + 3φ`, every rank-two module category has a connected
separable presentation with simple multiplicities `aᵢ`.

For the converse, compare the norm of a free module with the dimension
vector of all simples other than the regular one. Equality in Cauchy–Schwarz
and integrality of internal ends give a criterion for rank two.
-/

@[expose] public section
noncomputable section
namespace CatLib.GoldenRatio
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction Classical goldenRatio
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

universe v u w
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
  {ι : Type*} (e : ι ≃ SimpleClass C) (a b : ι → ℕ)
  (dims : ∀ i, fusionFPDim ℂ (e i).rep = a i + b i * φ)

/-- The object of the proposed algebra is specified by the multiplicities
`[A : Xᵢ] = aᵢ`. -/
def HasMultiplicities (A : C) : Prop := ∀ i, Module.finrank ℂ ((e i).rep ⟶ A) = a i

/-- A connected separable multiplication on an object with the given
multiplicities, up to choice of representative for the object. -/
def HasAlgebra : Prop :=
  ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 ∧
    HasMultiplicities e a A.X

section Action

variable {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] (ss : ∀ Y : M, IsFiniteSemisimple Y)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)

private abbrev mult (X : C) (j i : SimpleClass M) : ℕ :=
  Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)

include hd ss in
private theorem eigen (X : C) (m : SimpleClass M) :
    ∑ i, (mult X i m : ℝ) * d i.rep = fusionFPDim ℂ X * d m.rep := by
  simp_rw [mult, (ss (X ⊙ₗ m.rep)).finrank_simple_swap ℂ]
  rw [Frobenius.Local.dim_sum hd ss, hd.action]

include hd ss in
private theorem eigen_two {m n : SimpleClass M} (hne : m ≠ n)
    (cover : univ = {m, n}) (X : C) (s : SimpleClass M) :
    mult X m s * d m.rep + mult X n s * d n.rep = fusionFPDim ℂ X * d s.rep := by
  rw [← eigen ss hd X s, cover, sum_pair hne]

include hd ss in
private theorem ordered_weights (X : SimpleClass C)
    (hx : fusionFPDim ℂ X.rep = φ ∨ fusionFPDim ℂ X.rep = 1 + 3*φ)
    {m n : SimpleClass M} (hne : m ≠ n) (cover : univ = {m, n})
    (le : d m.rep ≤ d n.rep) : d n.rep = φ * d m.rep := by
  have h := eigen_two ss hd hne cover X.rep m
  have g := eigen_two ss hd hne cover X.rep n
  have h' := eigen_two ss hd hne cover (X.repᘁ : C) m
  have tr (i j : SimpleClass M) : mult (X.repᘁ : C) i j = mult X.rep j i :=
    Int.ofNat_injective (congrFun (congrFun (moduleActionMatrix_rightDual ℂ ss X.rep) i) j)
  rw [tr, tr, fusionFPDim_dual_rep] at h'
  have off := mul_right_cancel₀ (hd.simple_pos n).ne' (add_left_cancel (h.trans h'.symm))
  rw [off] at h
  exact weight_ratio (hd.simple_pos m) le hx h g

variable [FiniteAbelianCategory ℂ M]

include dims ss in
/-- In rank two the smaller simple gives a separable internal end with
multiplicities `aᵢ`. The action of `Xᵢ` on it has column `(aᵢ, bᵢ)`. -/
theorem algebra_of_rank_two (X : SimpleClass C)
    (hx : fusionFPDim ℂ X.rep = φ ∨ fusionFPDim ℂ X.rep = 1 + 3*φ)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (rank : Fintype.card (SimpleClass M) = 2) :
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 ∧
      HasMultiplicities e a A.X ∧
      ∃ F : ModuleEquivalence C M (RightModules A.X), F.toFunctor.Linear ℂ := by
  obtain ⟨s,t,st,cover⟩ := card_eq_two.mp (show (univ : Finset (SimpleClass M)).card = 2 from rank)
  let : Nonempty (SimpleClass M) := ⟨s⟩
  obtain ⟨d, ⟨hd, _⟩, _⟩ := existsUnique_moduleFPDimension ℂ irr ss
  obtain ⟨m,n,mn,all,le⟩ : ∃ m n : SimpleClass M, m ≠ n ∧ univ = {m,n} ∧ d m.rep ≤ d n.rep := by
    rcases le_total (d s.rep) (d t.rep) with h | h
    · exact ⟨s,t,st,cover,h⟩
    · exact ⟨t,s,st.symm,cover.trans (pair_comm s t),h⟩
  have ratio := ordered_weights ss hd X hx mn all le
  choose H rep using fun Y : M => ModuleInternalHom.exists_rep (C := C) ℂ m.rep Y
  let r (Y : M) := (rep Y).some
  refine ⟨endAlgebra (r m.rep), separable_endAlgebra ℂ r ss,
    CanonicalAlgebra.connected_internalEnd ℂ (r m.rep), ?_, reconstructionFromSimple ss irr m r,
    ModuleFunctor.linearOfAction ℂ (reconstructionFromSimple ss irr m r).toModuleFunctor⟩
  intro i
  let Y := (e i).rep
  let : (actionRight C m.rep).Additive := Functor.additive_of_preserves_binary_products _
  change Module.finrank ℂ (Y ⟶ H m.rep) = _
  rw [(actingHomLinearEquiv ℂ (r m.rep) Y).finrank_eq,
    ← (ss (Y ⊙ₗ m.rep)).finrank_simple_swap ℂ m]
  have h := eigen_two ss hd mn all (e i).rep m
  rw [ratio, dims, ← mul_assoc, ← add_mul] at h
  exact (coeff_nat (mul_right_cancel₀ (hd.simple_pos m).ne' h)).1

end Action

variable [Fintype ι]

include dims in
theorem dimension_expansion (Y : C) :
    fusionFPDim ℂ Y = ((∑ i, Module.finrank ℂ ((e i).rep ⟶ Y) * a i : ℕ) : ℝ) +
      (∑ i, Module.finrank ℂ ((e i).rep ⟶ Y) * b i : ℕ) * φ := by
  let := SimpleClass.fintype ℂ C
  rw [fusionFPDim_sum_simples, ← e.sum_comp]
  simp only [dims, Nat.cast_sum, Nat.cast_mul, sum_mul, ← sum_add_distrib, mul_add, mul_assoc]

section Converse

variable {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] (ss : ∀ Y : M, IsFiniteSemisimple Y)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)

include dims ss in
/-- The diagonal of `N(X)ᵀ N(X)` is the constant coefficient of `FPdim(X)²`. -/
private theorem column_norm (m : SimpleClass M)
    (diag : ∀ i, mult (e i).rep m m = a i) (p : ι) :
    ∑ i, mult (e p).rep i m ^ 2 = a p ^ 2 + b p ^ 2 := by
  let := SimpleClass.fintype ℂ C
  let X := (e p).rep
  let Y := (Xᘁ : C) ⊗ X
  have gram : ∑ i, mult X i m ^ 2 = mult Y m m := by
    apply Nat.cast_injective (R := ℤ)
    have h := congrFun (congrFun (moduleActionMatrix_tensor ℂ ss (Xᘁ : C) X) m) m
    rw [moduleActionMatrix_rightDual ℂ ss X, Matrix.mul_apply] at h
    simpa only [mult, Y, Matrix.transpose_apply, moduleActionMatrix, Nat.cast_sum, sq,
      Nat.cast_mul] using h.symm
  have decomp : mult Y m m = ∑ i, Module.finrank ℂ ((e i).rep ⟶ Y) * a i := by
    let : (actionRight C m.rep).Additive := Functor.additive_of_preserves_binary_products _
    have h := (IsMultifusionCategory.semisimple (k := ℂ) Y).finrank_map_sum ℂ
      (actionRight C m.rep) m.rep
    rw [← e.sum_comp] at h
    exact h.trans (sum_congr rfl fun i _ => congrArg (_ * ·) (diag i))
  have h := dimension_expansion e a b dims ((e p).repᘁ ⊗ (e p).rep)
  rw [fusionFPDim_tensor, fusionFPDim_dual_rep, dims] at h
  rw [gram, decomp]
  refine (coeff_nat (b := ∑ i, Module.finrank ℂ ((e i).rep ⟶ Y) * b i)
    (d := 2 * a p * b p + b p ^ 2) ?_).1
  push_cast at h ⊢
  unfold Y X
  linear_combination -h + (b p : ℝ)^2 * Real.goldenRatio_sq

variable [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (norm : ∑ i : SimpleClass M, d i.rep ^ 2 = fusionGlobalFPDim (C := C) ℂ)

include hd ss irr norm in
private theorem weight_sq (j : SimpleClass M) :
    d j.rep ^ 2 = ∑ i, (mult (e i).rep j j : ℝ) * fusionFPDim ℂ (e i).rep := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨H, ⟨r⟩⟩ := ModuleInternalHom.exists_rep (C := C) ℂ j.rep j.rep
  let : (actionRight C j.rep).Additive := Functor.additive_of_preserves_binary_products _
  rw [← Frobenius.Local.internalEnd_fpDim hd irr ss norm r,
    fusionFPDim_sum_simples, ← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [(actingHomLinearEquiv ℂ r (e i).rep).finrank_eq,
    ← (ss ((e i).rep ⊙ₗ j.rep)).finrank_simple_swap ℂ j]

include dims ss hd irr norm in
private theorem rank_of_diagonal (m : SimpleClass M)
    (diag : ∀ i, mult (e i).rep m m = a i)
    (p : ι) (hp : 0 < b p) {U V : ℕ}
    (base : ∑ i, (a i : ℝ) * fusionFPDim ℂ (e i).rep = U + V * φ)
    (total : fusionGlobalFPDim (C := C) ℂ = (1 + φ ^ 2) * (U + V * φ))
    (bound : ∀ t : ℕ, 0 < t → b p ^ 2 ∣ (U + 2 * V) * t ^ 2 → b p ≤ t) :
    Fintype.card (SimpleClass M) = 2 := by
  have small := weight_sq e ss hd irr norm m
  simp only [diag, base] at small
  let k (i : SimpleClass M) := mult (e p).rep i m
  apply card_of_moments m (fun i => d i.rep) k hp
  · rw [sum_erase_eq_sub (mem_univ m), norm, total, mul_pow, small]
    ring
  · unfold k
    rw [sum_erase_eq_sub (mem_univ m), eigen ss hd, diag, dims]
    ring
  · have gram : ∑ i, (k i : ℝ)^2 = (a p : ℝ)^2 + (b p : ℝ)^2 := by
      exact_mod_cast column_norm e a b dims ss m diag p
    rw [sum_erase_eq_sub (mem_univ m), gram]
    unfold k
    rw [diag]
    ring
  · intro i rel
    apply bound
    · by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at rel
      exact (mul_pos (Nat.cast_pos.mpr hp) (hd.simple_pos i)).ne' rel
    let f (j : ι) := mult (e j).rep i i
    let x := ∑ j, f j * a j
    let y := ∑ j, f j * b j
    have integral : d i.rep ^ 2 = x + y * φ := by
      rw [weight_sq e ss hd irr norm i]
      simp only [x, y, f, dims, Nat.cast_sum, Nat.cast_mul, sum_mul, ← sum_add_distrib,
        mul_add, mul_assoc]
    have sqrel := congrArg (· ^ 2) rel
    rw [mul_pow, mul_pow, mul_pow, integral, small] at sqrel
    have coeffs := coeff_nat (a := b p ^ 2 * x) (b := b p ^ 2 * y)
      (c := (U+V) * k i ^ 2) (d := (U+2*V) * k i ^ 2) (by
        push_cast
        linear_combination sqrel + (k i : ℝ)^2 * (U + V * φ + V) * Real.goldenRatio_sq)
    exact ⟨y, coeffs.2.symm⟩

end Converse

include dims in
/-- Rank of the category of right modules. The two dimension sums and
the divisibility test involve only the simple dimensions of `C`. -/
theorem rank_of_algebra (p : ι) (hp : 0 < b p) {U V : ℕ}
    (base : ∑ i, (a i : ℝ) * fusionFPDim ℂ (e i).rep = U + V * φ)
    (total : fusionGlobalFPDim (C := C) ℂ = (1 + φ ^ 2) * (U + V * φ))
    (bound : ∀ t : ℕ, 0 < t → b p ^ 2 ∣ (U + 2 * V) * t ^ 2 → b p ≤ t)
    (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1) (obj : HasMultiplicities e a A.X) :
    Nat.card (SimpleClass (RightModules A.X)) = 2 := by
  let := RightModules.finiteAbelian ℂ A
  let := SimpleClass.fintype ℂ (RightModules A.X)
  let ss := RightModules.semisimple_of_fusion ℂ sep
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep conn
  let R := RightModules.regular A.X
  let : Simple R := RightModules.simple_regular_of_finrank_one ℂ A.X (ss _) conn
  let m := SimpleClass.of R
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨m⟩
  obtain ⟨d, ⟨hd, norm⟩, _⟩ := existsUnique_moduleFPDimension ℂ irr ss
  rw [Nat.card_eq_fintype_card]
  refine rank_of_diagonal e a b dims ss hd irr norm m ?_ p hp base total bound
  intro i
  let X := (e i).rep
  have iden : Module.finrank ℂ (X ⊙ₗ R ⟶ R) = Module.finrank ℂ (X ⟶ A.X) :=
    (LinearAdjunction.homEquiv ℂ (rightModuleMonad A.X).adj X R).finrank_eq.symm
  unfold mult
  rw [(ss (X ⊙ₗ m.rep)).finrank_simple_swap ℂ m]
  exact (Linear.homCongr ℂ ((actionLeft _ X).mapIso (SimpleClass.repOfIso R))
    (SimpleClass.repOfIso R)).finrank_eq.trans (iden.trans (obj i))

/-- Existence of a finite semisimple, indecomposable linear action
with two isomorphism classes of simple objects. -/
def HasRankTwoModule (C : Type u) [Category.{v} C] [FusionCategory ℂ C] : Prop :=
  ∃ (M : Type (max u v)) (_ : Category.{v} M) (_ : Abelian M) (_ : Linear ℂ M)
    (_ : FiniteAbelianCategory ℂ M) (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M ℂ),
    (∀ Y : M, IsFiniteSemisimple Y) ∧ IsIndecomposableSemisimpleAction (C := C) (M := M) ∧
      Nat.card (SimpleClass M) = 2

include dims in
/-- The rank-two criterion, with the dimension sums supplied by the simple spectrum. -/
theorem rank_two_iff (p : ι)
    (hx : fusionFPDim ℂ (e p).rep = φ ∨ fusionFPDim ℂ (e p).rep = 1 + 3 * φ)
    (hp : 0 < b p) {U V : ℕ}
    (base : ∑ i, (a i : ℝ) * fusionFPDim ℂ (e i).rep = U + V * φ)
    (total : fusionGlobalFPDim (C := C) ℂ = (1 + φ ^ 2) * (U + V * φ))
    (bound : ∀ t : ℕ, 0 < t → b p ^ 2 ∣ (U + 2 * V) * t ^ 2 → b p ≤ t) :
    HasRankTwoModule C ↔ HasAlgebra e a := by
  constructor
  · rintro ⟨M, cat, ab, lin, fin, act, l, ss, irr, rank⟩
    let := SimpleClass.fintype ℂ M
    rw [Nat.card_eq_fintype_card] at rank
    obtain ⟨A, sep, conn, obj, _⟩ := algebra_of_rank_two e a b dims ss (e p) hx irr rank
    exact ⟨A, sep, conn, obj⟩
  · rintro ⟨A, sep, conn, obj⟩
    exact ⟨RightModules A.X, inferInstance, inferInstance, inferInstance,
      RightModules.finiteAbelian ℂ A, inferInstance, inferInstance,
      RightModules.semisimple_of_fusion ℂ sep,
      RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep conn,
      rank_of_algebra e a b dims p hp base total bound A sep conn obj⟩

end CatLib.GoldenRatio
