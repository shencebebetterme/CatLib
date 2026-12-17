/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:57:58 +08:00
-/
module

public import CatLib.TensorCategory.IntegralFiber.Basis
public import CatLib.TensorCategory.Exactness.TensorImages

/-! # Lifting tensor basis vectors through projective covers (EGNO 6.1.14)

Choose an element of Hom(P, Xᵢ ⊗ Xⱼ) for every pair of copies of Pᵢ and Pⱼ
in P. Projectivity lifts each element to the tensor product of the covers.
The sum of these lifts in P ⊗ P realizes all the chosen elements simultaneously.
This constructs the comparison without a choice of Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.SimpleProjectiveCovers
open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [Finite (SimpleClass C)] (P : SimpleProjectiveCovers C) (d : SimpleClass C → ℕ)

variable (c : ∀ i j : SimpleClass C, Module.Basis (Fin (d i) × Fin (d j)) k (P.biproduct d ⟶ i.rep ⊗ j.rep))

/-- One component of the lift, over the corresponding pair of simple objects. -/
def liftTensorComponent (a b : Slot d) : P.biproduct d ⟶ P.obj a.1 ⊗ P.obj b.1 := by
  letI : Projective (P.biproduct d) := projective_biproduct (fun z : Slot d => P.obj z.1)
  letI (i : SimpleClass C) : Epi (P.π i) := (P.isCover i).epi
  letI := MultiringCategory.epi_tensorHom k (P.π a.1) (P.π b.1)
  exact Projective.factorThru (c a.1 b.1 (a.2, b.2)) (P.π a.1 ⊗ₘ P.π b.1)

theorem liftTensorComponent_comp (a b : Slot d) :
    P.liftTensorComponent k d c a b ≫ (P.π a.1 ⊗ₘ P.π b.1) = c a.1 b.1 (a.2, b.2) := by
  simp only [liftTensorComponent, Projective.factorThru_comp]

/-- The comparison is represented by this map, which need not be coassociative. -/
def liftTensorBasis : P.biproduct d ⟶ P.biproduct d ⊗ P.biproduct d := by
  let := Fintype.ofFinite (SimpleClass C)
  let V (a : Slot d) := P.obj a.1
  exact ∑ s : Slot d × Slot d, P.liftTensorComponent k d c s.1 s.2 ≫
    (biproduct.ι V s.1 ⊗ₘ biproduct.ι V s.2)

/-- Composing with the chosen cover vectors picks out exactly one summand. -/
theorem liftTensorBasis_coverVector (i j : SimpleClass C) (m : Fin (d i)) (n : Fin (d j)) :
    P.liftTensorBasis k d c ≫ (P.coverVector d i m ⊗ₘ P.coverVector d j n) = c i j (m, n) := by
  let := Fintype.ofFinite (SimpleClass C)
  unfold liftTensorBasis
  rw [Preadditive.sum_comp, Finset.sum_eq_single (⟨i, m⟩, ⟨j, n⟩)]
  · rw [Category.assoc, tensorHom_comp_tensorHom, coverVector_self, coverVector_self]
    exact P.liftTensorComponent_comp k d c ⟨i, m⟩ ⟨j, n⟩
  · rintro ⟨a, b⟩ _ h
    rw [Category.assoc, tensorHom_comp_tensorHom]
    by_cases ha : a = ⟨i, m⟩
    · have hb : b ≠ ⟨j, n⟩ := fun hb => h (Prod.ext ha hb)
      rw [P.coverVector_ne d j n b hb, tensor_zero, comp_zero]
    · rw [P.coverVector_ne d i m a ha, zero_tensor, comp_zero]
  · simp

theorem liftTensorBasis_coverBasis (hs : IsSplit k C) (i j : SimpleClass C) (m : Fin (d i)) (n : Fin (d j)) :
    P.liftTensorBasis k d c ≫ (P.coverBasis d k hs i m ⊗ₘ P.coverBasis d k hs j n) =
      c i j (m, n) := by
  rw [coverBasis_apply, coverBasis_apply, liftTensorBasis_coverVector]

end CatLib.SimpleProjectiveCovers
