/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:08:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OddSymmetry
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.FusionCategory.Pointed.UnitCount

/-! # The canonical symmetric crossing in an odd pointed braided category -/

@[expose] public section
noncomputable section
namespace CatLib.OddCrossing
open CategoryTheory MonoidalCategory BraidedCategory Category
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
open PointedBraiding
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

/-- Raising the braiding to the odd order of the group of simples makes
it symmetric. No choice of trivialization of the associator is needed. -/
theorem of_pointed (h : IsPointedTensorCategory (C := C)) {N : ℕ} (odd : Odd N)
    (dim : fusionGlobalFPDim (C := C) k = N) : Symmetrizable C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := SimpleClass.fintype k C
  let : Finite (Skeleton C)ˣ := Finite.of_equiv _ (simpleClassEquivTensorUnits h)
  have card : Nat.card (Skeleton C)ˣ = N := by
    exact_mod_cast ((pointed_iff_card_units k).mp h).trans dim
  obtain ⟨n,rfl⟩ := odd
  apply of_simples (k := k) (IsMultifusionCategory.semisimple (k := k)) n
  intro i j
  let split := hasScalarEnd_unit k (C := C)
  let u := ((isTensorInvertible_iff_isUnit i.rep).mp (h _ inferInstance)).unit
  let v := ((isTensorInvertible_iff_isUnit j.rep).mp (h _ inferInstance)).unit
  let χ : (Skeleton C)ˣ →* kˣ := MonoidHom.mk' (fun a => monodromy split a v)
    (fun a b => monodromy_mul split a b v)
  refine ⟨χ u,?_,by rw [← card,← map_pow,pow_card_eq_one',map_one]⟩
  let e : i.rep ≅ rep u := (toSkeleton_eq_toSkeleton_iff.mp
    (toSkeleton_fromSkeleton_obj u.val).symm).some
  let f : j.rep ≅ rep v := (toSkeleton_eq_toSkeleton_iff.mp
    (toSkeleton_fromSkeleton_obj v.val).symm).some
  change (β_ i.rep j.rep).hom ≫ (β_ j.rep i.rep).hom = _
  apply (cancel_mono (e.hom ⊗ₘ f.hom)).mp
  rw [assoc,← braiding_naturality,← braiding_naturality_assoc,monodromy_spec split,
    Linear.smul_comp,Linear.comp_smul,comp_id,id_comp]
  rfl

end CatLib.OddCrossing
