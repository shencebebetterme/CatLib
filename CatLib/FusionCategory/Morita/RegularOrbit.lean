/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:54:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalIndex
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-! # Recognizing the regular action from a single orbit

If the internal end is the unit, the orbit functor sends distinct
simples to distinct simples. Equality of ranks then makes this
a module equivalence, even without an indecomposability assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u v
theorem regular_of_unit_end (k : Type*) [Field k] [IsAlgClosed k]
    {C M : Type u} [Category.{v} C] [FusionCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (ss : ∀ m : M, IsFiniteSemisimple m) (m : M) {H : M → C}
    (h : ∀ y, ModuleInternalHom C m y (H y)) (unit : H m ≅ 𝟙_ C)
    (rank : Nat.card (SimpleClass C) = Nat.card (SimpleClass M)) :
    Nonempty (ModuleEquivalence C M C) := by
  let := SimpleClass.fintype k M
  let F := actionRight C m
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  have gram (i j : SimpleClass C) : Module.finrank k (F.obj i.rep ⟶ F.obj j.rep) =
      if i = j then 1 else 0 := by
    let t : H (j.rep ⊙ₗ m) ≅ j.rep :=
      (lineator h j.rep m).symm ≪≫ whiskerLeftIso _ unit ≪≫ ρ_ _
    exact (actingHomLinearEquiv k (h (j.rep ⊙ₗ m)) i.rep).finrank_eq.symm.trans
      ((Linear.homCongr k (Iso.refl _) t).finrank_eq.trans (simpleClass_hom_finrank k i j))
  let (i : SimpleClass C) : Simple (F.obj i.rep) :=
    (ss _).simple_of_end_finrank_one k (by simpa using gram i i)
  let f (i : SimpleClass C) := SimpleClass.of (F.obj i.rep)
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨a⟩ := SimpleClass.of_eq_iff.mp eq
    have nz : 0 < Module.finrank k (F.obj i.rep ⟶ F.obj j.rep) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨a.hom,(isIso_iff_nonzero _).mp a.isIso_hom⟩
    by_contra ne
    rw [gram,ite_eq_right ne] at nz
    exact lt_irrefl _ nz
  let e := Equiv.ofBijective f (inj.bijective_of_nat_card_le rank.ge)
  let eq : F.IsEquivalence := SimpleClass.isEquivalence_of_simpleEquiv (k := k) F e
    (fun i => (SimpleClass.repOfIso (F.obj i.rep)).symm)
    (split_of_isAlgClosed M k) (IsMultifusionCategory.semisimple (k := k)) ss
  let E : ModuleEquivalence C C M := { toModuleFunctor := actionRightModuleFunctor m, isEquivalence := eq }
  exact ⟨E.inverse⟩

end CatLib.ModuleInternalHom
