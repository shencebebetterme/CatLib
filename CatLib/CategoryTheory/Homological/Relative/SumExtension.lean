/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:55:23 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.YonedaExtension
import Mathlib.CategoryTheory.Abelian.Refinements

/-! # Direct sums of allowable extensions

The split image of a direct sum is exhibited explicitly, so binary
biproducts need not have been chosen in the target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
attribute [local instance] Abelian.hasFiniteBiproducts

namespace RelativeExtension

variable (S : RelativeExtension U W Z) (T : RelativeExtension U W' Z')

theorem sum_zero : biprod.map S.i T.i ≫ biprod.map S.q T.q = 0 := by
  apply biprod.hom_ext
  · rw [assoc, biprod.map_fst, biprod.map_fst_assoc, S.seq.zero, comp_zero, zero_comp]
  · rw [assoc, biprod.map_snd, biprod.map_snd_assoc, T.seq.zero, comp_zero, zero_comp]

theorem sum_exact :
    (ShortComplex.mk _ _ (sum_zero S T)).ShortExact := by
  have := S.seq.mono
  have := T.seq.mono
  have := S.seq.epi
  have := T.seq.epi
  refine { exact := ?_ }
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro V f hf
  change f ≫ biprod.map S.q T.q = 0 at hf
  have h₁ : (f ≫ biprod.fst) ≫ S.q = 0 := by
    rw [assoc, ← biprod.map_fst S.q T.q, ← assoc, hf, zero_comp]
  have h₂ : (f ≫ biprod.snd) ≫ T.q = 0 := by
    rw [assoc, ← biprod.map_snd S.q T.q, ← assoc, hf, zero_comp]
  refine ⟨V, 𝟙 V, inferInstance, biprod.lift (S.seq.lift _ h₁) (T.seq.lift _ h₂), ?_⟩
  change 𝟙 V ≫ f = _ ≫ biprod.map S.i T.i
  apply biprod.hom_ext <;> simp

variable [Preadditive D] [U.Additive]

theorem sum_split : IsSplitEpi (U.map (biprod.map S.q T.q)) := by
  have := S.seq.split
  have := T.seq.split
  let l := U.map (biprod.fst : Z ⊞ Z' ⟶ Z) ≫ section_ (U.map S.q) ≫
    U.map (biprod.inl : S.middle ⟶ S.middle ⊞ T.middle)
  let r := U.map (biprod.snd : Z ⊞ Z' ⟶ Z') ≫ section_ (U.map T.q) ≫
    U.map (biprod.inr : T.middle ⟶ S.middle ⊞ T.middle)
  refine IsSplitEpi.mk' ⟨l + r, ?_⟩
  dsimp [l, r]
  rw [Preadditive.add_comp, assoc, assoc, ← U.map_comp, biprod.inl_map, U.map_comp,
    IsSplitEpi.id_assoc, assoc, assoc, ← U.map_comp (biprod.inr), biprod.inr_map,
    U.map_comp, IsSplitEpi.id_assoc, ← U.map_comp, ← U.map_comp, ← U.map_add,
    biprod.total, U.map_id]

def sum : RelativeExtension U (W ⊞ W') (Z ⊞ Z') :=
  ⟨_, _, _, sum_zero S T, sum_exact S T, sum_split S T⟩

theorem sum_fst : (sum S T).Maps S biprod.fst biprod.fst :=
  ⟨biprod.fst, biprod.map_fst _ _, (biprod.map_fst _ _).symm⟩

theorem sum_snd : (sum S T).Maps T biprod.snd biprod.snd :=
  ⟨biprod.snd, biprod.map_snd _ _, (biprod.map_snd _ _).symm⟩

end RelativeExtension

end CatLib
