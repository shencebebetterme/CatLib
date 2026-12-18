/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:02:46 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.FiniteLineators
public import CatLib.FusionCategory.Unitarity.Actions
public import CatLib.FusionCategory.Unitarity.Iteration

/-! # Torsion of the lineator defect modulo natural automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable {C M N : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} N]
  [UnitaryFusionCategory C]
  [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
  [Abelian N] [Linear ℂ N] [FiniteAbelianCategory ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
variable [CStarCategory M] [CStarCategory N] [DaggerAction C M] [DaggerAction C N]
  {F : M ⥤ N}

/-- Change of module structure by a natural automorphism of the identity on M. -/
def boundary (F : M ⥤ N) (X : C) (m : M) : Aut (𝟭 M) →* End (F.obj (X ⊙ₗ m)) where
  toFun a := End.of (F.map (X ⊴ₗ a.asIso.hom.app m ≫ a.asIso.inv.app (X ⊙ₗ m)))
  map_one' := by
    apply End.ext
    change F.map (X ⊴ₗ 𝟙 m ≫ 𝟙 _) = 𝟙 _
    simp
  map_mul' a b := by
    apply End.ext
    simp only [Aut.mul_asIso,Iso.trans_hom,Iso.trans_inv,NatTrans.comp_app,
      End.mul_asHom,← F.map_comp,actionHomRight_comp,Category.assoc]
    have h := b.asIso.inv.naturality (X ⊴ₗ a.asIso.hom.app m)
    have e := b.asIso.inv.naturality (a.asIso.inv.app (X ⊙ₗ m))
    simp only [Functor.id_map,Functor.id_obj] at h e
    rw [← reassoc_of% h,e]

variable [F.IsEquivalence] (h : PreservesDagger F) (L : F.LeftLinear C)

/-- The positive square on the target of the lineator. -/
def defect (L : F.LeftLinear C) (X : C) (m : M) :=
  End.of (dagger (line L X m) ≫ line L X m)

@[instance_reducible] private def iter (h : PreservesDagger F) (L : F.LeftLinear C) : ℕ → F.LeftLinear C
  | 0 => L
  | n+1 => advance h (iter h L n) L

omit [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N] [LinearModuleCategory C M ℂ]
  [LinearModuleCategory C N ℂ] in
private theorem iter_add (i d : ℕ) (X : C) (m : M) :
    line (iter h L (i+d)) X m = line (iter h L i) X m ≫ (defect L X m ^ d).asHom := by
  induction d with
  | zero => exact (Category.comp_id _).symm
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ',End.mul_asHom,← Category.assoc,← ih]
    rfl

variable [F.Additive] [F.Linear ℂ]
variable (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
include h sM sN

/-- A simultaneous power identity for the lineator. -/
theorem defect_power :
    ∃ (d : ℕ) (_ : 0 < d) (a : Aut (𝟭 M)), ∀ X m, defect L X m ^ d = boundary F X m a := by
  obtain ⟨i,j,lt,⟨e⟩⟩ := repetition sM sN F (iter h L)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  let g : F ≅ F := ModuleFunctor.forget.mapIso e
  obtain ⟨a,ha⟩ := Unitary.lift g
  refine ⟨d,by omega, Aut.of a.symm, fun X m => End.ext ?_⟩
  have eq := e.hom.comm X m
  change line (iter h L i) X m ≫ g.hom.app (X ⊙ₗ m) =
    X ⊴ₗ g.hom.app m ≫ line (iter h L (i+d)) X m at eq
  let := iter h L i
  have iso : IsIso (line (iter h L i) X m) := inferInstanceAs (IsIso (μₗ F X m))
  rw [iter_add, ← ha, ← ha, ← Category.assoc] at eq
  erw [line_nat (iter h L i) X (a.hom.app m), Category.assoc, cancel_epi] at eq
  change _ = F.map (X ⊴ₗ a.inv.app m ≫ a.hom.app (X ⊙ₗ m))
  rw [F.map_comp, eq, ← Category.assoc, ← F.map_comp,← actionHomRight_comp,
    a.inv_hom_id_app,actionHomRight_id,F.map_id,Category.id_comp]

end CatLib.Unitary.Modules
