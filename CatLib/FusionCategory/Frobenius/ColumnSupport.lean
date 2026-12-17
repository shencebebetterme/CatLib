/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:59:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorSupport
public import CatLib.FusionCategory.Frobenius.ColumnProduct
public import CatLib.FusionCategory.Frobenius.HighDegree

/-! # Support of multihomogeneous columns

The final degree estimate of Proposition 3.1 of Hexagon 2612.01644v2
for the actual column modules of the braid coinvariants. Refine the
positive invariants in the finite generation recursion by content.
For a fixed high content, every monomial that survives projection has
a power of the full-content ideal as a factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits BraidCoinvariants
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {I : Type*} [Fintype I] {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]

local notation "Q" => (⨁ F)
local notation "R" => InvariantAlgebra Q
local notation "M" => ColumnModule Q
local notation "ι" => DirectSum.of

theorem weight_content {n : ℕ} (w : Fin n → I) : weight (content w) = n := by
  unfold weight content
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv w), Fintype.card_fin]

theorem weight_of_mem {n : ℕ} {c : I → ℕ} (hc : c ∈ contents I n) : weight c = n := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hc
  exact weight_content w

/-- A column in the total direct sum supported in one content. -/
def HasContent {U : C} (c : I → ℕ) (x : M U) : Prop :=
  ∃ b : U ⟶ grade F c, x = ι (columns Q U) (weight c) (b ≫ includeGrade F c)

/-- The color projection applied degree by degree. -/
def projectColumn (U : C) (c : I → ℕ) : M U →+ M U :=
  DirectSum.map (α := columns Q U) (β := columns Q U)
    (fun n => Preadditive.rightComp U (projector F n c))

variable {U : C} {c d : I → ℕ} {n : ℕ}

theorem projectColumn_of (c : I → ℕ) (f : columns Q U n) :
    projectColumn F U c (ι (columns Q U) n f) =
      ι (columns Q U) n (f ≫ projector F n c) := by
  rw [projectColumn, DirectSum.map_of]
  rfl

theorem hasContent_projector (hc : c ∈ contents I n) (f : columns Q U n) :
    HasContent F c (ι (columns Q U) n (f ≫ projector F n c)) := by
  obtain rfl := (weight_of_mem hc).symm
  exact ⟨f ≫ toPiece F _ c, by rw [Category.assoc, includeGrade, toPiece, fromPiece, image.fac]⟩

theorem sum_columns (f : columns Q U n) :
    ι (columns Q U) n f =
      ∑ c : ↥(contents I n), ι (columns Q U) n (f ≫ projector F n c.val) := by
  have eq : (∑ c : ↥(contents I n), projector F n c.val) = 𝟙 _ :=
    (Finset.sum_attach (contents I n) (projector F n)).trans (sum_projector F n)
  rw [← map_sum, ← Preadditive.comp_sum, eq, Category.comp_id]

theorem content_one : HasContent F 0 (1 : R) := by
  refine ⟨gradedUnit F, ?_⟩
  change ι (columns Q (𝟙_ C)) 0 (π Q 0) = _
  exact of_eq_of_cast Q weight_zero.symm (gradedUnit_includeGrade F).symm

variable {F}

theorem HasContent.project {x : M U} (hx : HasContent F c x) :
    projectColumn F U c x = x := by
  obtain ⟨b, rfl⟩ := hx
  rw [projectColumn_of, Category.assoc]
  have eq : projector F (weight c) c = toPiece F _ c ≫ fromPiece F _ c :=
    (image.fac _).symm
  rw [eq, includeGrade, fromPiece_toPiece_assoc]

theorem HasContent.project_zero {x : M U} (hx : HasContent F c x) (hne : c ≠ d) :
    projectColumn F U d x = 0 := by
  obtain ⟨b, rfl⟩ := hx
  rw [projectColumn_of, Category.assoc]
  have eq : projector F (weight c) d = toPiece F _ d ≫ fromPiece F _ d :=
    (image.fac _).symm
  rw [eq, includeGrade, fromPiece_toPiece_ne_assoc F _ hne, zero_comp, comp_zero, map_zero]

theorem HasContent.smul {r : R} {x : M U}
    (hr : HasContent F c r) (hx : HasContent F d x) : HasContent F (c + d) (r • x) := by
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨b,rfl⟩ := hx
  refine ⟨(λ_ U).inv ≫ (a ⊗ₘ b) ≫ gradedMul F c d, ?_⟩
  rw [of_smul_of]
  apply of_eq_of_cast Q (weight_add c d).symm
  simp only [act, Category.assoc, gradedMul_includeGrade, tensorHom_comp_tensorHom_assoc]

theorem HasContent.mul {r s : R} (hr : HasContent F c r) (hs : HasContent F d s) :
    HasContent F (c + d) (r * s) := hr.smul hs

theorem HasContent.mem_fullIdeal {r : R} (hr : HasContent F c r) (hc : ∀ i, 0 < c i) :
    r ∈ fullIdeal F := by
  obtain ⟨a, ha⟩ := hr
  exact Ideal.subset_span ⟨c, hc, a, ha⟩

theorem HasContent.pow {r : R} (hr : HasContent F c r) (m : ℕ) :
    HasContent F (m • c) (r ^ m) := by
  induction m with
  | zero => rw [zero_smul, pow_zero]; exact content_one F
  | succ m ih => rw [succ_nsmul, pow_succ]; exact ih.mul hr

section Monomials
variable {J : Type*} {x : J → InvariantAlgebra (⨁ F)} {δ : J → I → ℕ}

/-- Homogeneous invariants are the tensor-unit case of homogeneous columns. -/
abbrev HasInvariantContent (F : I → C) [HasBiproduct F] (c : I → ℕ)
    (v : InvariantAlgebra (⨁ F)) := HasContent F (U := 𝟙_ C) c v

theorem content_prod (hx : ∀ j, HasInvariantContent F (δ j) (x j)) (s : Finset J) :
    HasInvariantContent F (∑ j ∈ s, δ j) (∏ j ∈ s, x j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact content_one F
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hx i).mul ih

theorem content_monomial [Fintype J] (hx : ∀ j, HasInvariantContent F (δ j) (x j))
    (e : J → ℕ) :
    HasInvariantContent F (Hochschild.degree δ e) (∏ j, x j ^ e j) := by
  have eq : Hochschild.degree δ e = ∑ j, e j • δ j := by
    funext i
    simp [Hochschild.degree, Finset.sum_apply]
  rw [eq]
  exact content_prod (x := fun j => x j ^ e j) (δ := fun j => e j • δ j)
    (fun j => (hx j).pow (e j)) _

theorem monomial_succ {D : Type*} [CommMonoid D] [Fintype J] (x : J → D) (e : J → ℕ) (l : J) :
    (∏ j, x j ^ (e j + if j = l then 1 else 0)) = (∏ j, x j ^ e j) * x l := by
  simp only [pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single l]
  · simp
  · intro j _ h
    simp [h]
  · simp

end Monomials

variable (F)

/-- The positive invariant generators of the recursion, separated by content. -/
abbrev ColorSlot (t : ℕ) :=
  Σ i : PositiveSlot ℂ Q t, ↥(contents I (i.1.val + 1))

variable {t : ℕ}

def colorDegree (j : ColorSlot F t) : I → ℕ := j.2.val

def colorGenerator (j : ColorSlot F t) : R :=
  ι (invariants Q) (j.1.1.val + 1) (positiveBasis ℂ Q j.1 ≫ projector F _ j.2.val)

theorem colorGenerator_content (j : ColorSlot F t) :
    HasInvariantContent F (colorDegree F j) (colorGenerator F j) :=
  hasContent_projector F j.2.property (positiveBasis ℂ Q j.1)

theorem colorGenerator_sum (i : PositiveSlot ℂ Q t) :
    ι (invariants Q) (i.1.val + 1) (positiveBasis ℂ Q i) =
      ∑ c : ↥(contents I (i.1.val + 1)), colorGenerator F ⟨i, c⟩ :=
  sum_columns F (positiveBasis ℂ Q i)

local notation "δ" => colorDegree F (t := t)
local notation "χ" => colorGenerator F (t := t)

/-- The projection of a shifted monomial is either zero, or the
multidegree forces the monomial into the required ideal power. -/
private theorem project_low (N : Submodule R (M U)) (h : ℕ)
    (kill : ∀ r ∈ fullIdeal F ^ h, ∀ m : M U, r • m ∈ N)
    (high : ∀ i, t + h * (∑ j, (δ) j i) ≤ c i)
    (e : ColorSlot F t → ℕ) {m : M U} (hm : HasContent F d m) (hd : weight d < t) :
    projectColumn F U c ((∏ j, (χ) j ^ e j) • m) ∈ N := by
  have hx := content_monomial (colorGenerator_content F) e
  have hs := hx.smul hm
  by_cases eq : Hochschild.degree (δ) e + d = c
  · subst c
    rw [hs.project]
    apply kill _ (Hochschild.monomial_mem_power (δ) (χ) (fullIdeal F) _ e h _) m
    · intro b hb
      exact (content_monomial (colorGenerator_content F) b).mem_fullIdeal hb
    · intro i
      have hi : d i < t :=
        (Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt hd
      have he := high i
      rw [Pi.add_apply] at he
      omega
  · rw [hs.project_zero eq]
    exact N.zero_mem

/-- Project after each monomial shift. In the positive-recursion step,
absorbing one homogeneous invariant just increases a single exponent. -/
private theorem project_shift (N : Submodule R (M U)) (h : ℕ)
    (kill : ∀ r ∈ fullIdeal F ^ h, ∀ m : M U, r • m ∈ N)
    (ht : IsZero (positiveQuotient ℂ Q t))
    (high : ∀ i, t + h * (∑ j, (δ) j i) ≤ c i)
    (m : M U) (e : ColorSlot F t → ℕ) :
    projectColumn F U c ((∏ j, (χ) j ^ e j) • m) ∈ N := by
  refine induction_of_quotient ℂ Q ht (U := U)
    (fun y => ∀ a : ColorSlot F t → ℕ,
      projectColumn F U c ((∏ j, (χ) j ^ a j) • y) ∈ N) ?_ ?_ ?_ ?_ m e
  · intro a
    rw [smul_zero, map_zero]
    exact N.zero_mem
  · intro y z hy hz a
    rw [smul_add, map_add]
    exact N.add_mem (hy a) (hz a)
  · intro n hn f a
    rw [sum_columns F f, Finset.smul_sum, map_sum]
    apply N.sum_mem
    intro d _
    exact project_low F N h kill high a (hasContent_projector F d.property f)
      ((weight_of_mem d.property).trans_lt hn)
  · intro i y hy a
    rw [colorGenerator_sum F i, Finset.sum_smul, Finset.smul_sum, map_sum]
    apply N.sum_mem
    intro d _
    rw [← mul_smul, ← monomial_succ (χ) a ⟨i,d⟩]
    exact hy _

variable (U)

/-- An annihilating power on a quotient of the actual column module
forces every column of sufficiently high multidegree into the submodule.
There is no homogeneity assumption on the submodule. -/
theorem high_degree_mem (N : Submodule R (M U)) (h : ℕ)
    (kill : ∀ r ∈ fullIdeal F ^ h, ∀ m : M U, r • m ∈ N) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ b : U ⟶ grade F c,
      ι (columns Q U) (weight c) (b ≫ includeGrade F c) ∈ N := by
  obtain ⟨t, ht⟩ := exists_zero_positiveQuotient Q
  let width (i : I) := t + h * (∑ j : ColorSlot F t, colorDegree F j i)
  refine ⟨Finset.univ.sup width, fun c hc b => ?_⟩
  let m := ι (columns Q U) (weight c) (b ≫ includeGrade F c)
  have hm : HasContent F c m := ⟨b,rfl⟩
  have hw (i : I) : width i ≤ c i :=
    (Finset.le_sup (f := width) (Finset.mem_univ i)).trans (hc i)
  have h' := project_shift F N h kill ht hw m 0
  simpa only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul, hm.project] using h'

/-- A localized surjection away from the closed set defined by the
full-content ideal covers all sufficiently high multidegrees. -/
theorem high_degree_mem_range {L : Type*} [AddCommGroup L] [Module R L]
    (f : L →ₗ[R] M U)
    (hloc : ∀ (p : Ideal R) [p.IsMaximal], ¬ fullIdeal F ≤ p →
      Function.Surjective (LocalizedModule.map p.primeCompl f)) :
    ∃ bound : ℕ, ∀ c : I → ℕ, (∀ i, bound ≤ c i) → ∀ b : U ⟶ grade F c,
      ι (columns Q U) (weight c) (b ≫ includeGrade F c) ∈ LinearMap.range f := by
  obtain ⟨h, hh⟩ := exists_power_smul_mem_columns Q U f (fullIdeal F) hloc
  exact high_degree_mem F U _ h hh

end CatLib.Frobenius.ColoredBraid
