/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:22:01 +08:00
-/
module

public import CatLib.Models.SuperVectorSpaces
public import CatLib.FusionCategory.Symmetric.ProperCondensation
public import CatLib.FusionCategory.Symmetric.DrinfeldTrace

/-! # A transparent odd line acts freely on simples

For the odd line in super vector spaces, the Drinfeld trace is the trace of
minus the identity on a one-dimensional space. A braided functor preserves this
trace. Tensoring by its image cannot fix a centralizing simple (EGNO 9.15.4(i)).
-/

@[expose] public section
noncomputable section
namespace CatLib.SVec
open CategoryTheory MonoidalCategory FusionCenter SuperVectorSpaces
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

/-- The odd line has Drinfeld dimension minus one for its Koszul symmetry. -/
theorem drinfeldDimension_oddLine : drinfeldDimension k (oddLine k) = -1 := by
  let := FiniteGroupRepresentations.rigid k ParityGroup.{u}
  let := FusionCategory.ofExisting k (FDRep k ParityGroup.{u})
  let L : FDRep k ParityGroup.{u} := FDRep.of (sign k)
  let z := Tannaka.groupParity (FGModuleCat k) generator.{u} (fun g => mul_comm g _) generator_sq
  let F := Action.forget (FGModuleCat k) ParityGroup.{u} ⋙ (ModuleCat.isFG k).ι
  have fib : IsFiberFunctor k F := by
    let (X : FDRep k ParityGroup.{u}) : Projective X :=
      projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
    have ex := exact_of_all_projective F
    exact ⟨inferInstance, inferInstance, ex.1, ex.2, fun X => inferInstanceAs (FiniteDimensional k X)⟩
  have plain : symmetricDimension k L = 1 :=
    (fib.symmetricDimension_eq_finrank L).trans (by change (Module.finrank k k : k) = 1; simp)
  have eq := z.dimension_koszul k L
  rw [show z.app L = -𝟙 L from parity_oddLine k, map_neg,
    ribbonTrace_id_eq_pivotalDimension] at eq
  have dim : symmetricDimension k (oddLine k) = -1 := eq.trans (congrArg Neg.neg plain)
  exact (symmetricDimension_eq_drinfeldDimension k (oddLine k)).symm.trans dim

/-- In a braided fusion category, a simple object centralizing the image of the odd
line under a braided tensor functor is never fixed by tensoring with it. -/
theorem oddLine_tensor_not_iso {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (F : SVec k ⥤ C) [F.Braided] [F.Linear k] (Y : C) [Simple Y]
    (h : Centralizes (F.obj (oddLine k)) Y) : ¬ Nonempty (F.obj (oddLine k) ⊗ Y ≅ Y) := by
  apply not_tensor_iso_of_drinfeldDimension k h
  rw [drinfeldDimension_map, drinfeldDimension_oddLine]
  norm_num

end CatLib.SVec
