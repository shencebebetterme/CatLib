module

public import CatLib.FusionCategory.Frobenius.PartialTraceEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The cyclic shift construction in Lemma 8.1

On the direct sum of `W, X ⊗ W, …, X^(m-1) ⊗ W` the forward shift has
weight `a`. The return arrow is the iterated action, retracted into
`W` and weighted by `a⁻¹ ^ (m - 1)`. The projections and inclusions
need only have norm at most one, even for the single-summand case.
See Hexagon 2612.01644v1, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordNormBounds
open CategoryTheory MonoidalCategory Limits
open scoped NNReal

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [HasFiniteBiproducts C] {p : PivotalStructure C}
    {Word : C → Prop} (s : WordNormBounds p Word)

/-- Closure of words under finite sums and contractivity of their coordinate
inclusions and projections. -/
structure DirectSumBounds : Prop where
  word : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → Word (⨁ U)
  incl : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, s.size (biproduct.ι U j) ≤ 1
  proj : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, s.size (biproduct.π U j) ≤ 1

variable [MonoidalPreadditive C] {X W B : C}

/-- Assemble bounded transition maps into a single morphism on the sum.
The relation with `L` is checked on each summand. -/
private theorem assemble (hs : s.DirectSumBounds) (hX : Word X)
    {m : ℕ} (U : Fin m → C) (hU : ∀ j, Word (U j)) (L : X ⊗ B ⟶ B)
    (q : (⨁ U) ⟶ B) (r : ℝ≥0)
    (step : ∀ j, ∃ F : X ⊗ U j ⟶ ⨁ U,
      F ≫ q = X ◁ (biproduct.ι U j ≫ q) ≫ L ∧ s.size F ≤ r) :
    ∃ M : X ⊗ (⨁ U) ⟶ ⨁ U, M ≫ q = X ◁ q ≫ L ∧ s.size M ≤ r := by
  choose F hF hbound using step
  have hp := hs.word U hU
  refine ⟨∑ j, X ◁ biproduct.π U j ≫ F j, ?_, ?_⟩
  · rw [Preadditive.sum_comp]
    simp_rw [Category.assoc, hF, ← Category.assoc, ← whiskerLeft_comp,
      ← Category.assoc (biproduct.π U _)]
    rw [← Preadditive.sum_comp, ← whiskerLeft_sum, ← Preadditive.sum_comp,
      biproduct.total, Category.id_comp]
  · refine s.sum_le (s.tensor hX hp) hp _ _ _ fun j ↦ ?_
    refine (s.comp_le (s.tensor hX hp) (s.tensor hX (hU j)) hp _ _).trans
      ((mul_le_of_le_one_left (by simp) ?_).trans (hbound j))
    rw [← id_tensorHom, s.tensor_eq hX hX hp (hU j)]
    exact mul_le_one' (s.id_le hX) (hs.proj U hU j)

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

/-- Construct the intertwining epimorphism and the norm-controlled shift.
Surjectivity of the absolute value allows a shift of size `R^(1/m)` for
every strict upper bound `R`, also when the return arrow is zero. -/
theorem hasControlledShifts (hs : s.DirectSumBounds) (v : AbsoluteValue k ℝ≥0)
    (full : Function.Surjective v)
    (scalar : ∀ {A D}, Word A → Word D → ∀ (a : k) (f : A ⟶ D), s.size (a • f) = v a * s.size f)
    (hX : Word X) (hW : Word W) (L : X ⊗ B ⟶ B)
    (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B) :
    s.HasControlledShifts L π i := by
  intro m hm R hR
  obtain ⟨a, ha⟩ := full (R ^ ((m : ℝ)⁻¹))
  have hv : v a ^ m = R := by rw [ha, NNReal.rpow_inv_natCast_pow _ hm.ne']
  have hRpos : 0 < R := lt_of_le_of_lt (by simp) hR
  have hpos : 0 < v a := by
    apply pos_of_ne_zero
    intro h
    rw [h, zero_pow hm.ne'] at hv
    exact hRpos.ne hv
  have hn : a ≠ 0 := by
    intro h
    exact hpos.ne (by rw [h, map_zero])
  let U : Fin m → C := fun j ↦ actionWord X W j.val
  have hw (n : ℕ) : Word (actionWord X W n) := by
    induction n with
    | zero => exact hW
    | succ _ ih => exact s.tensor hX ih
  have hU (j) : Word (U j) := hw _
  have hp := hs.word U hU
  let q : (⨁ U) ⟶ B := biproduct.desc (fun j ↦ a⁻¹ ^ j.val • iteratedAction L π j.val)
  have hq (j) : biproduct.ι U j ≫ q = a⁻¹ ^ j.val • iteratedAction L π j.val :=
    biproduct.ι_desc _ j
  let inc : W ⟶ ⨁ U := biproduct.ι U ⟨0, hm⟩
  have hq₀ : inc ≫ q = π := by
    refine (hq ⟨0, hm⟩).trans ?_
    change a⁻¹ ^ (0 : ℕ) • π = π
    rw [pow_zero, one_smul]
  have hepi : Epi q := epi_of_epi_fac
    (show (i ≫ inc) ≫ q = 𝟙 B by rw [Category.assoc, hq₀, hi])
  suffices ∃ M : X ⊗ (⨁ U) ⟶ ⨁ U, M ≫ q = X ◁ q ≫ L ∧ s.size M ≤ v a by
    obtain ⟨M, hM, hsize⟩ := this
    exact ⟨_, hp, M, q, hepi, hM, (pow_le_pow_left₀ (by simp) hsize m).trans_eq hv⟩
  apply s.assemble hs hX U hU L q
  rintro ⟨j, hj⟩
  rw [hq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  change ∃ F : actionWord X W (j+1) ⟶ ⨁ U,
    F ≫ q = a⁻¹ ^ j • iteratedAction L π (j+1) ∧ s.size F ≤ v a
  by_cases hnext : j + 1 < m
  · let b : Fin m := ⟨j+1, hnext⟩
    refine ⟨a • biproduct.ι U b, ?_, ?_⟩
    · rw [Linear.smul_comp, hq, smul_smul]
      change (a * a⁻¹ ^ (j+1)) • iteratedAction L π (j+1) = _
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    · rw [scalar (hU b) hp]
      exact mul_le_of_le_one_right (by simp) (hs.incl U hU b)
  · have last : m = j + 1 := by omega
    let A := iteratedAction L π (j+1) ≫ i
    refine ⟨a⁻¹ ^ j • (A ≫ inc), ?_, ?_⟩
    · rw [Linear.smul_comp, Category.assoc, hq₀]
      simp only [A, Category.assoc, hi, Category.comp_id]
    · have hA : s.size A ≤ v a ^ j * v a := by
        rw [last] at hv hR
        rw [← pow_succ, hv]
        exact hR.le
      rw [scalar (hw (j+1)) hp, map_pow, map_inv₀, inv_pow,
        inv_mul_le_iff₀ (pow_pos hpos j)]
      exact (s.comp_le (hw (j+1)) hW hp A _).trans
        ((mul_le_of_le_one_right (by simp) (hs.incl U hU ⟨0, hm⟩)).trans hA)

/-- Lemma 8.1 given the word norm estimates and scalar lifts. With the
input `W` retracted onto `B`, the norm of the partial trace to the
`m`th power is at most the norm of the retracted `m`-fold action. -/
theorem partialTrace_pow_le (hs : s.DirectSumBounds) (v : AbsoluteValue k ℝ≥0)
    (full : Function.Surjective v)
    (scalar : ∀ {A D}, Word A → Word D → ∀ (a : k) (f : A ⟶ D), s.size (a • f) = v a * s.size f)
    (hX : Word X) (hW : Word W) (hl : s.HasScalarLifts B) (L : X ⊗ B ⟶ B)
    (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B) (m : ℕ) (hm : 0 < m) :
    s.size (actionPartialTrace p L) ^ m ≤ s.size (iteratedAction L π m ≫ i) :=
  s.trace_pow_le hX hl (s.hasControlledShifts hs v full scalar hX hW L π i hi) m hm

end CatLib.Frobenius.WordNormBounds
