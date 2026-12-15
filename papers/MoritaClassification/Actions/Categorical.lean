module

public import papers.MoritaClassification.Actions.RankTen
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.FusionCategory.AlgebraModuleAction

/-! # Theorem 9.1, from the free-module Gram computation to categorical rank -/

@[expose] public section

namespace CatLib.MoritaClassification.Actions.RankTen

open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped Classical MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- In a semisimple module category, suppose the 24 free objects are dominant
and their Hom dimensions are the path counts for the object `𝟙 ⊕ P ⊕ Q`.
Then the category has exactly ten simple classes. -/
theorem categorical_rank (k : Type*) [Field k] [IsAlgClosed k] {M : Type*} [Category* M]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Fintype (SimpleClass M)]
    (L : Fin 24 → M) (ss : ∀ i, IsFiniteSemisimple (L i))
    (hom : ∀ v w, (Module.finrank k (L v ⟶ L w) : ℤ) = gram v w)
    (dom : ∀ i : SimpleClass M, ∃ v, Module.finrank k (i.rep ⟶ L v) ≠ 0) :
    Fintype.card (SimpleClass M) = 10 := by
  let F : Matrix (Fin 24) (SimpleClass M) ℤ := Matrix.of fun v i =>
    (Module.finrank k (i.rep ⟶ L v) : ℤ)
  apply card_eq_ten F
  · ext v w
    rw [← hom, Matrix.mul_apply]
    have e := (ss w).finrank_map_sum k (𝟭 M) (L v)
    simp only [Functor.id_obj] at e
    rw [e, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F, Matrix.of_apply, transpose_apply, Nat.cast_mul,
      (ss v).finrank_simple_swap k i, mul_comm]
  · intro i
    obtain ⟨v, h⟩ := dom i
    exact ⟨v, Nat.cast_ne_zero.mpr h⟩

section Dominance

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {I : Type*} [Fintype I] (e : I ≃ SimpleClass C)
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (ss : ∀ X : M, IsFiniteSemisimple X)

include ss in
/-- Every simple module appears in some translate of the chosen generator. -/
theorem dominates (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (m i : SimpleClass M) : ∃ j, moduleActionMatrix k (e j).rep i m ≠ 0 := by
  let := SimpleClass.fintype k C
  obtain ⟨X, f, hf⟩ := irr.exists_translate_epi ss m i
  have ne : f ≠ 0 := by
    intro h
    exact id_nonzero i.rep ((cancel_epi f).mp (by simp [h]))
  have pos : 0 < Module.finrank k (i.rep ⟶ X ⊙ₗ m.rep) := by
    rw [(ss _).finrank_simple_swap k i]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, ne⟩
  by_contra! all
  have vanish : moduleActionMatrix k X i m = 0 := by
    rw [moduleActionMatrix_expand k, ← e.sum_comp]
    simp only [Matrix.sum_apply, Matrix.smul_apply, all, smul_zero, Finset.sum_const_zero]
  exact (Nat.cast_ne_zero.mpr pos.ne' : (Module.finrank k (i.rep ⟶ X ⊙ₗ m.rep) : ℤ) ≠ 0) vanish

/-- Factor the free-module Gram matrix as `F Fᵀ` by recording multiplicities of
the simple right modules. The free–forgetful adjunction computes its entries
inside the original fusion category. -/
theorem gram_of_algebra_carrier (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1) :
    let _ := RightModules.finiteAbelian k A
    let _ := SimpleClass.fintype k (RightModules A.X)
    ∃ F : Matrix I (SimpleClass (RightModules A.X)) ℤ,
      (∀ i j, (F * Fᵀ) i j = (Module.finrank k ((e i).rep ⟶ (e j).rep ⊗ A.X) : ℤ)) ∧
      (∀ j, ∃ i, F i j ≠ 0) ∧
      ∀ i j, F i j = (Module.finrank k ((e i).rep ⟶ j.rep.A) : ℤ) := by
  let := RightModules.finiteAbelian k A
  let := SimpleClass.fintype k (RightModules A.X)
  let sem := RightModules.semisimple_of_fusion k sep
  let irr := RightModules.indecomposable_of_separable_of_finrank_one k A.X sep conn
  let S := RightModules.regular A.X
  let : Simple S := RightModules.simple_regular_of_finrank_one k A.X (sem _) conn
  let m := SimpleClass.of S
  let L (i : I) := (e i).rep ⊙ₗ m.rep
  let F : Matrix I (SimpleClass (RightModules A.X)) ℤ := Matrix.of fun i j =>
    (Module.finrank k (j.rep ⟶ L i) : ℤ)
  let iso (v : I) : L v ≅ (e v).rep ⊙ₗ S :=
    (actionLeft _ (e v).rep).mapIso (SimpleClass.repOfIso S)
  have carrier (i : I) (j : SimpleClass (RightModules A.X)) :
      F i j = (Module.finrank k ((e i).rep ⟶ j.rep.A) : ℤ) := by
    change (Module.finrank k (j.rep ⟶ L i) : ℤ) = _
    rw [(sem (L i)).finrank_simple_swap k j]
    exact congrArg Nat.cast ((Linear.homCongr k (iso i) (Iso.refl j.rep)).finrank_eq.trans
      (LinearAdjunction.homEquiv k (rightModuleMonad A.X).adj (e i).rep j.rep).finrank_eq.symm)
  refine ⟨F, ?_, dominates k e sem irr m, carrier⟩
  intro i j
  have adj : Module.finrank k (L i ⟶ L j) =
      Module.finrank k ((e i).rep ⟶ (e j).rep ⊗ A.X) :=
    (Linear.homCongr k (iso i) (iso j)).finrank_eq.trans
      (LinearAdjunction.homEquiv k (rightModuleMonad A.X).adj (e i).rep
        ((e j).rep ⊙ₗ S)).finrank_eq.symm
  rw [← adj, Matrix.mul_apply]
  have eq := (sem (L j)).finrank_map_sum k (𝟭 _) (L i)
  simp only [Functor.id_obj] at eq
  rw [eq, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [F, Matrix.of_apply, transpose_apply, Nat.cast_mul,
    (sem (L i)).finrank_simple_swap k a, mul_comm]

/-- The Gram matrix admits a dominant integral factorization. -/
theorem gram_of_algebra (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1) :
    let _ := RightModules.finiteAbelian k A
    let _ := SimpleClass.fintype k (RightModules A.X)
    ∃ F : Matrix I (SimpleClass (RightModules A.X)) ℤ,
      (∀ i j, (F * Fᵀ) i j = (Module.finrank k ((e i).rep ⟶ (e j).rep ⊗ A.X) : ℤ)) ∧
      ∀ j, ∃ i, F i j ≠ 0 := by
  obtain ⟨F, gram, dom, _⟩ := gram_of_algebra_carrier k e A sep conn
  exact ⟨F, gram, dom⟩

end Dominance

end CatLib.MoritaClassification.Actions.RankTen
