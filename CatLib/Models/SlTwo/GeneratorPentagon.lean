/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:55:04 +08:00
-/
module

public import CatLib.Models.SlTwo.Generator
public import CatLib.Models.SlTwo.RacahOrthogonality
public import CatLib.Models.SlTwo.RacahFundamentalOrthogonality
public import CatLib.FusionCategory.FusionChannels.Pentagon

/-! # The two-term pentagon on the fundamental weight

At positive level `k` it suffices to check the pentagon on the permitted
input and output trees, with final label `1`. Only the summands `y = t - 1`
and `y = t + 1` can occur. At the two walls of the alcove just one survives.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

variable {k : ℕ} {K : Type}

/-- The sum over immediate neighbors of `t` in the level alcove `0,…,k`. -/
def neighborSum [AddZeroClass K] (t : Weight k) (f : Weight k → K) : K :=
  (if h : 0 < t.val then f ⟨t.val - 1, by omega⟩ else 0) +
    (if h : t.val < k then f ⟨t.val + 1, by omega⟩ else 0)

/-- If `f` is supported on the two neighbors of `t`, its total sum has at most
two terms. The formula includes `t = 0` and `t = k`. -/
theorem sum_eq_neighborSum [AddCommMonoid K] (t : Weight k) (f : Weight k → K)
    (supp : ∀ y, f y ≠ 0 → y.val + 1 = t.val ∨ t.val + 1 = y.val) :
    ∑ y, f y = neighborSum t f := by
  let lo (y : Weight k) : K :=
    if ht : 0 < t.val then if y = ⟨t.val-1, by omega⟩ then f y else 0 else 0
  let hi (y : Weight k) : K :=
    if ht : t.val < k then if y = ⟨t.val+1, by omega⟩ then f y else 0 else 0
  have decomp (y : Weight k) : f y = lo y + hi y := by
    by_cases hy : f y = 0
    · simp [lo, hi, hy]
    rcases supp y hy with h | h
    · have ht : 0 < t.val := by omega
      have hlo : y = ⟨t.val-1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hhi : hi y = 0 := by
        unfold hi
        split
        · exact ite_eq_right (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
        · rfl
      rw [hhi, add_zero]
      unfold lo
      rw [dite_eq_left ht, ite_eq_left hlo]
    · have ht : t.val < k := by omega
      have hhi : y = ⟨t.val+1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hlo : lo y = 0 := by
        unfold lo
        split
        · exact ite_eq_right (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
        · rfl
      rw [hlo, zero_add]
      unfold hi
      rw [dite_eq_left ht, ite_eq_left hhi]
  calc
    ∑ y, f y = ∑ y, (lo y + hi y) := Finset.sum_congr rfl fun y _ => decomp y
    _ = neighborSum t f := by
      rw [Finset.sum_add_distrib]
      by_cases hl : 0 < t.val <;> by_cases hu : t.val < k <;> simp [lo, hi, neighborSum, hl, hu]

variable [Field K]

/-- The last input is the fundamental weight `1`. Only the six channel
constraints on the external trees are required. In particular `p = e ± 1`
and `z = c ± 1`, with both labels in the alcove. -/
def GeneratorPentagon (hk : 1 ≤ k)
    (F : Weight k → Weight k → Weight k → Weight k → Weight k → Weight k → K) : Prop :=
  ∀ a b c e x p z t : Weight k,
    (channels k).allows a b x → (channels k).allows x c p →
    (channels k).allows p ⟨1, by omega⟩ e → (channels k).allows c ⟨1, by omega⟩ z →
    (channels k).allows b z t → (channels k).allows a t e →
    neighborSum t (fun y => F a b c p x y * F a y ⟨1, by omega⟩ e p t *
        F b c ⟨1, by omega⟩ t y z) =
      F x c ⟨1, by omega⟩ e p z * F a b z e x t

/-- Local support at `y ⊗ 1 → t` reduces the unrestricted scalar equation
to `neighborSum t` on the permitted trees. -/
theorem generatorPentagon_iff (hk : 1 ≤ k) (A : (channels k).SupportedCoefficients K) :
    GeneratorPentagon hk A.F ↔ A.ChannelPentagon ⟨1, by omega⟩ := by
  let o : Weight k := ⟨1, by omega⟩
  have hsum (a b c e x p z t : Weight k) :
      ∑ y, A.F a b c p x y * A.F a y o e p t * A.F b c o t y z =
        neighborSum t (fun y => A.F a b c p x y * A.F a y o e p t * A.F b c o t y z) := by
    apply sum_eq_neighborSum
    intro y hy
    have hs := A.supported _ _ _ _ _ _ (right_ne_zero_of_mul hy)
    simp only [Bool.and_eq_true] at hs
    have hc : (channels k).allows y ⟨1, by omega⟩ t := hs.1.1.2
    rw [allows_iff, fusion_one_right hk] at hc
    simp at hc
    tauto
  constructor
  · intro h a b c e x p z t
    by_cases hl : (channels k).allows a b x ∧ (channels k).allows x c p ∧ (channels k).allows p o e
    · by_cases hr : (channels k).allows c o z ∧ (channels k).allows b z t ∧ (channels k).allows a t e
      · exact (hsum a b c e x p z t).trans (h a b c e x p z t hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2)
      · exact A.pentagon_off a b c o e x p z t hr
    · exact A.pentagon_off_left a b c o e x p z t hl
  · intro h a b c e x p z t _ _ _ _ _ _
    exact (hsum a b c e x p z t).symm.trans (h a b c e x p z t)

/-- Propagation from the two-term equation to every final input `d`.
Column orthogonality is needed only at `1`. -/
theorem pentagon_of_generator (hk : 1 ≤ k) (A : (channels k).SupportedCoefficients K)
    (cols : A.ColumnsAt ⟨1, by omega⟩) (gen : GeneratorPentagon hk A.F)
    (a b c d e x p z t : Weight k) :
    ∑ y, A.F a b c p x y * A.F a y d e p t * A.F b c d t y z =
      A.F x c d e p z * A.F a b z e x t := by
  have init := (generatorPentagon_iff hk A).mp gen
  exact induction_of_fusion_one_right hk init
    (fun _ _ h ha => A.channelPentagon_of_fusion h ha init cols) d a b c e x p z t

/-- The Racah formula as a supported family, before proving coherence or
orthogonality of its entries. -/
def racahCoefficients (k : ℕ) : (channels k).SupportedCoefficients ℂ :=
  ⟨racahF k, racahF_supported k⟩

/-- For the Racah coefficients, the two-term identity on admissible paths
implies every scalar pentagon at positive level. -/
theorem racahF_pentagon_of_generator (hk : 1 ≤ k) (gen : GeneratorPentagon hk (racahF k))
    (a b c d e x p z t : Weight k) :
    ∑ y, racahF k a b c p x y * racahF k a y d e p t * racahF k b c d t y z =
      racahF k x c d e p z * racahF k a b z e x t :=
  pentagon_of_generator hk (racahCoefficients k) (racahF_columns_one hk) gen a b c d e x p z t

/-- At level zero the only Racah coefficient is the unit entry `1`. -/
theorem racahF_pentagon_zero (a b c d e x p z t : Weight 0) :
    ∑ y, racahF 0 a b c p x y * racahF 0 a y d e p t * racahF 0 b c d t y z =
      racahF 0 x c d e p z * racahF 0 a b z e x t := by
  have h := racahF_triangle 0 0 0 0 (by decide)
  rw [Fin.eq_zero a, Fin.eq_zero b, Fin.eq_zero c, Fin.eq_zero d, Fin.eq_zero e,
    Fin.eq_zero x, Fin.eq_zero p, Fin.eq_zero z, Fin.eq_zero t, Fin.sum_univ_one]
  simp [h]

end CatLib.SlTwo
