/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:05:40 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Symmetrize
public import CatLib.GroupTheory.PrimeProduct.Dihedral
public import CatLib.Models.FiniteGroupRepresentations.Restriction
public import CatLib.FusionCategory.Grading.PrimeCentralRepresentation
public import CatLib.FusionCategory.Finiteness.PointedDual

/-! # The dihedral representation category in dimension twice an odd prime -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "B" => invertibles ℂ C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
variable {q : ℕ} (prime : q.Prime) (large : 2 < q)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((2*q : ℕ) : ℝ))


open FiniteGroupRepresentations
set_option synthInstance.maxSize 4096

include prime large dim in
/-- The dihedral group here has order twice the subscript. -/
theorem dihedral (np : ¬ IsPointedTensorCategory (C := C)) :
    ∃ E : C ≌ FDRep ℂ (DihedralGroup q),
      E.functor.Linear ℂ ∧ E.functor.Additive ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨G,g,t,card,E,l,a,⟨m⟩⟩ :=
    OddSquarefree.representation_of_symmetrizable (symmetrizable prime large dim np)
  have n : Nat.card G = 2*q := by exact_mod_cast card.symm.trans dim
  have na : ¬ IsMulCommutative G := by
    intro ab
    let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    exact np ((pointed_iff_of_monoidal_equivalence E).mpr
      (pointed_of_commutative (K := ℂ) (G := G)))
  obtain ⟨f⟩ := PrimeProduct.dihedral_of_twice_prime prime large n na
  obtain ⟨D,l',a',⟨m'⟩⟩ := equivalent_of_iso ℂ f
  let := l
  let := a
  let := l'
  let := a'
  exact ⟨E.trans D,by change (E.functor ⋙ D.functor).Linear ℂ; infer_instance,
    by change (E.functor ⋙ D.functor).Additive; infer_instance,⟨inferInstance⟩⟩

/-- Yu, Proposition 4.1. The equivalence is linear and monoidal. -/
theorem premodular_six (P : PivotalStructure C) (hs : P.IsSpherical)
    (size : (∑ i : L, pivotalDimension ℂ P i.rep ^ 2) = (6:ℂ)) :
    IsIntegralFusion (C := C) ℂ ∧ (IsPointedTensorCategory (C := C) ∨
      ∃ E : C ≌ FDRep ℂ (Equiv.Perm (Fin 3)),
        E.functor.Linear ℂ ∧ E.functor.Additive ∧ Nonempty E.functor.Monoidal) := by
  refine ⟨integral_six P hs size, or_iff_not_imp_left.mpr fun np => ?_⟩
  have val : fusionGlobalFPDim (C := C) ℂ = ((2*3 : ℕ):ℝ) := by
    apply Complex.ofReal_injective
    rw [weak_eq P hs (six P hs size),size]
    norm_num
  obtain ⟨E,l,a,⟨m⟩⟩ := dihedral (by decide : Nat.Prime 3) (by decide) val np
  let G := Equiv.Perm (Fin 3)
  have n : Nat.card G = 2*3 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  have na : ¬ IsMulCommutative G := by
    intro ab
    let x : G := Equiv.swap 0 1
    let y : G := Equiv.swap 1 2
    exact (by decide : x*y ≠ y*x) (mul_comm x y)
  obtain ⟨f⟩ := PrimeProduct.dihedral_of_twice_prime (by decide : Nat.Prime 3) (by decide) n na
  obtain ⟨D,l',a',⟨m'⟩⟩ := equivalent_of_iso ℂ f.symm
  let := l
  let := a
  let := l'
  let := a'
  exact ⟨E.trans D,by change (E.functor ⋙ D.functor).Linear ℂ; infer_instance,
    by change (E.functor ⋙ D.functor).Additive; infer_instance,⟨inferInstance⟩⟩

end CatLib.SmallGlobal
