/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:48:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PentagonInduction
public import CatLib.FusionCategory.FusionChannels.Category

/-! # Reassociation before imposing coherence

Supported matrices give a natural map `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`.
If their columns are orthonormal when the last input is `c`, this map is a
split epimorphism at the line in degree `c`. No other matrix needs an inverse.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.FusionChannels

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- A coefficient `F a b c d x y` may be nonzero only when both fusion paths
from `a,b,c` to `d` through `x` and `y` are allowed. -/
structure SupportedCoefficients (k : Type) [Field k] where
  /-- Matrix entry with input channel `x` and output channel `y`. -/
  F : I → I → I → I → I → I → k
  supported (a b c d x y : I) : F a b c d x y ≠ 0 →
    (N.allows a b x && N.allows x c d && N.allows b c y && N.allows a y d) = true

variable {N}

/-- Forget all the coherence and orthogonality laws of a recoupling system. -/
def Recoupling.coefficients (A : N.Recoupling k) : N.SupportedCoefficients k :=
  ⟨A.F, A.supported⟩

namespace SupportedCoefficients

variable (A : N.SupportedCoefficients k)

/-- Extend `F a b c d x y` to arbitrary graded vectors by trilinearity. -/
def forward (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ⟶ N.tensor X (N.tensor Y Z) :=
  hom fun d ↦ N.desc _ Z d fun x c ↦ N.desc X Y x fun a b ↦
    ∑ y, A.F a b c d x y • rightTree (N := N) X Y Z a b c d y

/-- The transpose matrix gives a reverse map. It is a section whenever the columns are orthonormal. -/
def transpose (X Y Z : GradedVec k I) : N.tensor X (N.tensor Y Z) ⟶ N.tensor (N.tensor X Y) Z :=
  hom fun d ↦ N.desc X _ d fun a y ↦
    { toFun := fun u ↦ N.desc Y Z y fun b c ↦
        (∑ x, A.F a b c d x y • leftTree (N := N) X Y Z a b c d x) u
      map_add' := by
        intro u v
        apply N.tensor_ext
        intro b c h w z
        simp [h, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        apply N.tensor_ext
        intro b c h w z
        simp [h] }

theorem forward_pure (X Y Z : GradedVec k I) (a b c d t : I)
    (u : Fiber X a) (v : Fiber Y b) (w : Fiber Z c) :
    component (forward A X Y Z) d (N.pure _ Z t c d (N.pure X Y a b t u v) w) =
      ∑ y, A.F a b c d t y • N.pure X _ a y d u (N.pure Y Z b c y v w) := by
  by_cases h : N.allows a b t ∧ N.allows t c d
  · simp [forward, h.1, h.2, LinearMap.sum_apply, rightTree]
  · have zero (y : I) : A.F a b c d t y = 0 := by
      by_contra hn
      have hs := A.supported a b c d t y hn
      simp_all
    rcases not_and_or.mp h with ha | ht <;> simp [pure, *]

theorem transpose_pure (X Y Z : GradedVec k I) (a b c d t : I)
    (u : Fiber X a) (v : Fiber Y b) (w : Fiber Z c) :
    component (transpose A X Y Z) d (N.pure X _ a t d u (N.pure Y Z b c t v w)) =
      ∑ x, A.F a b c d x t • N.pure _ Z x c d (N.pure X Y a b x u v) w := by
  by_cases h : N.allows b c t ∧ N.allows a t d
  · simp [transpose, h.1, h.2, LinearMap.sum_apply, leftTree, LinearMap.compr₂_apply]
  · have zero (x : I) : A.F a b c d x t = 0 := by
      by_contra hn
      have hs := A.supported a b c d x t hn
      simp_all
    rcases not_and_or.mp h with hb | ht <;> simp [pure, *]

/-- The bifunctor `N.tensor` with the natural forward reassociation given by `A.F`. -/
def reassociation : TensorReassociation (GradedVec k I) where
  tensor := N.tensor
  map := N.tensorHom
  map_id := N.tensorHom_id
  map_comp := N.tensorHom_comp
  α := A.forward
  naturality f g h := by
    apply N.leftTriple_hom_ext
    intro a b c d i x y z
    simp [forward_pure]

/-- Orthogonality of the columns restricted to the final label `c`. -/
def ColumnsAt (c : I) : Prop :=
  ∀ a b d x y : I, ∑ z, A.F a b c d z x * A.F a b c d z y =
    if x = y ∧ (N.allows b c x && N.allows a x d) then 1 else 0

/-- For the input `Z = line k c` the transpose is a section of the forward map. -/
theorem transpose_forward_line {c : I} (hc : A.ColumnsAt c) (X Y : GradedVec k I) :
    A.transpose X Y (GradedVec.line k c) ≫ A.forward X Y (GradedVec.line k c) = 𝟙 _ := by
  apply N.rightTriple_hom_ext
  intro a b u d i x y z
  by_cases hu : c = u
  · subst u
    simp only [component_comp, component_id, forward_pure, transpose_pure, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hc a b d i]
    by_cases h : N.allows b c i ∧ N.allows a i d
    · simp [h.1, h.2, ite_smul]
    · rcases not_and_or.mp h with hi | hd <;> simp [pure, *]
  · have hz : z = 0 := @Subsingleton.elim _ (GradedVec.line_off k hu) _ _
    simp [hz]

/-- Local column orthogonality implies the cancellation needed to propagate
the pentagon when tensoring on the right with `line k c`. -/
theorem epi_forward_line {c : I} (hc : A.ColumnsAt c) (X Y : GradedVec k I) :
    Epi (A.forward X Y (GradedVec.line k c)) := by
  constructor
  intro _ f g h
  simpa only [← Category.assoc, A.transpose_forward_line hc, Category.id_comp] using
    congrArg (A.transpose X Y (GradedVec.line k c) ≫ ·) h

end SupportedCoefficients
end CatLib.FusionChannels
