/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:58:29 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionSupport
public import CatLib.Models.SlTwo.AlgebraGraphs
public import CatLib.LinearAlgebra.IntegralGram

/-! # The integral Gram matrix of SU(2) induction

The ambient multiplicities of an algebra determine all inner products
between the induced simple lines. The simple modules give an integral
Gram factor without zero columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : ℕ} (A : SU2 k) [MonObj A]
local notation "J" => SimpleClass (RightModules A)
local notation "F" => Monad.free (rightModuleMonad A)

def inductionMatrix : Matrix (Weight k) J ℤ :=
  Matrix.of fun i j => Module.finrank ℂ ((F).obj (line k i) ⟶ j.rep)

theorem inductionMatrix_dom (j : J) : ∃ i, inductionMatrix A i j ≠ 0 := by
  by_contra! z
  apply id_nonzero j.rep
  apply Monad.Algebra.Hom.ext
  change 𝟙 j.rep.A = 0
  apply Semisimple.map_ext_simple (𝟭 (SU2 k)) (IsMultifusionCategory.semisimple (k:=ℂ) j.rep.A)
  intro t f
  obtain ⟨i,rfl⟩ := (labels k).surjective t
  change f ≫ 𝟙 _ = f ≫ 0
  rw [Category.comp_id,Limits.comp_zero]
  by_contra nz
  let e : (labels k i).rep ≅ line k i := SimpleClass.repOfIso (line k i)
  have nf : e.inv ≫ f ≠ 0 := fun o => nz (by simpa using congrArg (fun g => e.hom ≫ g) o)
  have nonzero : 0 < Module.finrank ℂ (line k i ⟶ j.rep.A) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,nf⟩
  have l := adjointHomLinearEquiv ℂ (RightModules.freeAdjunction A) (line k i) j.rep
  have zi : Module.finrank ℂ ((F).obj (line k i) ⟶ j.rep) = 0 := by
    exact_mod_cast (show (Module.finrank ℂ ((F).obj (line k i) ⟶ j.rep) : ℤ) = 0 from z i)
  exact nonzero.ne' (l.finrank_eq.trans zi)

theorem induction_gram [Fintype J] (sep : IsSeparableAlgebraObject A)
    (i j : Weight k) :
    (inductionMatrix A * (inductionMatrix A)ᵀ) i j =
      ∑ a : Weight k, (Module.finrank ℂ (line k a ⟶ A) : ℤ) * fusion k j a i := by
  let := SimpleClass.fintype ℂ (SU2 k)
  let ss := RightModules.semisimple_of_fusion ℂ sep
  have v := (ss ((F).obj (line k j))).finrank_map_sum ℂ (𝟭 (RightModules A)) ((F).obj (line k i))
  simp only [Functor.id_obj] at v
  have g : (inductionMatrix A * (inductionMatrix A)ᵀ) i j =
      (Module.finrank ℂ ((F).obj (line k i) ⟶ (F).obj (line k j)) : ℤ) := by
    rw [v,Matrix.mul_apply,Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ss ((F).obj (line k j))).finrank_simple_swap ℂ l,Nat.cast_mul,mul_comm]
    rfl
  erw [g,← (adjointHomLinearEquiv ℂ (RightModules.freeAdjunction A) (line k i) ((F).obj (line k j))).finrank_eq]
  change (Module.finrank ℂ (line k i ⟶ line k j ⊗ A) : ℤ) = _
  erw [hom_finrank_map_eq_sum_simples ℂ (tensorLeft (line k j)) (line k i) A,
    ← Equiv.sum_comp (labels k),Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let e : (labels k a).rep ≅ line k a := SimpleClass.repOfIso (line k a)
  rw [Nat.cast_mul,(Linear.homCongr ℂ e (Iso.refl A)).finrank_eq,
    (Linear.homCongr ℂ (Iso.refl (line k i)) ((tensorLeft (line k j)).mapIso e)).finrank_eq]
  exact congrArg (fun n : ℕ => (Module.finrank ℂ (line k a ⟶ A) : ℤ) * n) (multiplicity k j a i)

omit [MonObj A] in
theorem induction_gram_sum_support {s : Finset ℕ}
    (sup : ∀ a, Module.finrank ℂ (line k a ⟶ A) = if a.val ∈ s then 1 else 0)
    (i j : Weight k) :
    ∑ a : Weight k, (Module.finrank ℂ (line k a ⟶ A) : ℤ) * fusion k j a i =
      ∑ a ∈ Finset.univ.filter (fun a : Weight k => a.val ∈ s), (fusion k j a i : ℤ) := by
  rw [Finset.sum_filter]
  simp only [sup,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]

/-- Computing the Gram matrix only needs the support because the
multiplicities in the vacuum block are at most one. -/
theorem induction_gram_support [Fintype J] (sep : IsSeparableAlgebraObject A)
    {s : Finset ℕ} (sup : ∀ a, Module.finrank ℂ (line k a ⟶ A) =
      if a.val ∈ s then 1 else 0) (i j : Weight k) :
    (inductionMatrix A * (inductionMatrix A)ᵀ) i j =
      ∑ a ∈ Finset.univ.filter (fun a : Weight k => a.val ∈ s), (fusion k j a i : ℤ) := by
  rw [induction_gram A sep,induction_gram_sum_support A sup]

end CatLib.SlTwo.SU2
