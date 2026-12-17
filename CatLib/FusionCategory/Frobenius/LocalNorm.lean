/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:46:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneTrace
public import CatLib.FusionCategory.Frobenius.PartialTraceEstimate

/-! # Reading the local dimension bound inside a single word

In §8.2 of Hexagon 2612.01644v2 the simple summand `X` of `V` need not
itself be a word. Precomposing by the exterior square of the retraction
gives a nonzero eigenvector in the endomorphism algebra of the word
`V ⊠ V`. Only that endomorphism space needs to carry a norm.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open scoped TensorProduct CategoryTheory.Prod NNReal

universe l v
attribute [local instance] FusionCategory.reverseTensor
variable (k : Type l) [Field k] [IsAlgClosed k]
    {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) (p : PivotalStructure C)
    {r : PivotalStructure E} {Word : E → Prop} (s : WordNormBounds r Word)
    (w : AbsoluteValue k ℝ≥0)
    (scalar : ∀ {A B}, Word A → Word B → ∀ (c : k) (f : A ⟶ B), s.size (c • f) = w c * s.size f)
    {X V : C} [Simple X] (i : X ⟶ V) (q : V ⟶ X) (hiq : i ≫ q = 𝟙 X) (D : k)
local notation "J" => T.tensor.obj

include hiq

/-- The exterior square of the summand projection is a nonzero right
eigenvector for postcomposition by the diagonal. -/
theorem deligneDiagonal_eigenvector :
    ∃ e : (J).obj (V, mop V) ⟶ (J).obj (V, mop V), e ≠ 0 ∧
      e ≫ (deligneDiagonal k T p V D).asHom = (D / pivotalDimension k p X) • e := by
  refine ⟨(J).map (q ×ₘ q.mop) ≫ (J).map (i ×ₘ i.mop), ?_, ?_⟩
  · have h : q ≫ i ≠ 0 := by
      intro hz
      apply id_nonzero X
      calc
        _ = i ≫ (q ≫ i) ≫ q := by rw [Category.assoc, hiq, Category.comp_id, hiq]
        _ = 0 := by simp [hz]
    rw [← CategoryTheory.Functor.map_comp]
    change (J).map ((q ≫ i) ×ₘ (q ≫ i).mop) ≠ 0
    rw [← deligneHom_tmul, map_ne_zero_iff _ (deligneHom k T V V V V).injective]
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k h
    let f := (TensorProduct.rid k (V ⟶ V)).toLinearMap.comp (φ.lTensor _)
    intro he
    exact h (by simpa [f, hφ] using congrArg f he)
  · rw [Category.assoc, deligneDiagonal_flip, Linear.comp_smul]

variable (hword : Word (T.tensor.obj.obj (V, mop V)))
include scalar hword

/-- A bound on the diagonal itself bounds each simple dimension ratio.
The size of the auxiliary endomorphism cancels, regardless of its value. -/
theorem ratio_le_diagonal :
    w (D / pivotalDimension k p X) ≤ s.size (deligneDiagonal k T p V D).asHom := by
  obtain ⟨e, he, hΩ⟩ := deligneDiagonal_eigenvector k T p i q hiq D
  have h := s.comp_le hword hword hword e (deligneDiagonal k T p V D).asHom
  rw [hΩ, scalar hword hword, mul_comm (s.size e)] at h
  exact le_of_mul_le_mul_right h (s.pos hword hword e he)

/-- A contractive diagonal yields the local inequality in §8.2. -/
theorem ratio_le_one_of_diagonal (hnorm : s.size (deligneDiagonal k T p V D).asHom ≤ 1) :
    w (D / pivotalDimension k p X) ≤ 1 :=
  (ratio_le_diagonal k T p s w scalar i q hiq D hword).trans hnorm

/-- It suffices to give a contractive endomorphism satisfying the closing
formula in the actual Deligne product. -/
theorem ratio_le_one_of_deligneTrace [T.tensor.obj.Monoidal]
    (hL : ∀ (A : C) [Simple A],
      pivotalDimension k r ((J).obj (A, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension k p A)
    (hR : ∀ (A : C) [Simple A],
      pivotalDimension k r ((J).obj (𝟙_ C, mop A)) = pivotalDimension k p A)
    (t : End ((J).obj (V, mop V)))
    (ht : ∀ a b : V ⟶ V, comparisonTrace k r.iso _ ((J).map (a ×ₘ b.mop) ≫ t.asHom) =
      D * comparisonTrace k p.iso V (a ≫ b))
    (hnorm : s.size t.asHom ≤ 1) : w (D / pivotalDimension k p X) ≤ 1 := by
  rw [(deligneTrace_iff k T p r hL hR D t).mp ht] at hnorm
  exact ratio_le_one_of_diagonal k T p s w scalar i q hiq D hword hnorm

end CatLib.Frobenius
