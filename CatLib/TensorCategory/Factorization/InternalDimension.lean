/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:55:47 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.InternalProjectives
public import CatLib.TensorCategory.Factorization.IntersectionBound

/-! # The product dimension formula with internal projective covers -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]

local notation "O" => products k i j
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C

/-- The sum in Basak–Gelaki §3 formed inside the abelian subcategory AC.
The FP dimensions themselves are computed in B. -/
def productDim : ℝ := by
  let := finite_products k i j
  let := FiniteAbelianCategory.finite_simples (k := k) (C := (O).FullSubcategory)
  let := Fintype.ofFinite (SimpleClass (O).FullSubcategory)
  let R := SimpleProjectiveCovers.choose k (O).FullSubcategory
  exact ∑ s : SimpleClass (O).FullSubcategory, fpDim k s.rep.obj * fpDim k (R.obj s).obj

private theorem pair_sum [Fintype (SimpleClass (O).FullSubcategory)]
    (D : SimpleProjectiveCovers (O).FullSubcategory)
    (X : A) [Projective X] (Y : C) [Projective Y] :
    (∑ s : SimpleClass (O).FullSubcategory,
      (Module.finrank k (i.obj X ⊗ j.obj Y ⟶ s.rep.obj) : ℝ) * fpDim k (D.obj s).obj) =
      fpDim k (i.obj X ⊗ j.obj Y) := by
  have := pair_projective k i j X Y
  have t : fpDim k ((O).ι.obj (pair k i j X Y)) =
      ∑ s : SimpleClass (O).FullSubcategory,
        (Module.finrank k (pair k i j X Y ⟶ s.rep) : ℝ) * fpDim k ((O).ι.obj (D.obj s)) := by
    let V := fun a : (s : SimpleClass (O).FullSubcategory) ×
      Fin (Module.finrank k (pair k i j X Y ⟶ s.rep)) => D.obj a.1
    have := preservesLargeFiniteBiproduct (O).ι V
    let e := (O).ι.mapIso (D.decomposition k (split_of_isAlgClosed _ k) (pair k i j X Y)) ≪≫
      (O).ι.mapBiproduct V
    rw [fpDim_iso k e,fpDim_biproduct,Fintype.sum_sigma]
    simp [V]
  refine Eq.trans ?_ t.symm
  refine Finset.sum_congr rfl fun s _ => ?_
  have e := (LinearEquiv.ofBijective
    ((O).ι.mapLinearMap k (X:=pair k i j X Y) (Y:=s.rep))
    ⟨(O).ι.map_injective,(O).ι.map_surjective⟩).finrank_eq
  rw [e]
  rfl

variable [i.Full] [j.Full]

/-- The intrinsic version of Proposition 3.7 needs neither exactness on
B nor semisimplicity of the intersection. -/
theorem product_dimension :
    globalFPDim k A * globalFPDim k C = productDim k i j * commonDim k i j := by
  let := finite_products k i j
  let := FiniteAbelianCategory.finite_simples (k := k) (C := (O).FullSubcategory)
  let := Fintype.ofFinite (SimpleClass (O).FullSubcategory)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A)
  let := Fintype.ofFinite (SimpleClass A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let D := SimpleProjectiveCovers.choose k (O).FullSubcategory
  calc
    _ = ∑ s : SimpleClass (O).FullSubcategory,
        pairWeight (k := k) i j s.rep.obj * fpDim k (D.obj s).obj := by
      rw [globalFPDim_eq_sum,globalFPDim_eq_sum,Finset.sum_mul]
      unfold pairWeight
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := SimpleClass (O).FullSubcategory))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum,Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      let U := i.obj ((P).obj x) ⊗ j.obj ((Q).obj y)
      have d : fpDim k U = fpDim k ((P).obj x) * fpDim k ((Q).obj y) := by
        unfold U
        rw [fpDim_tensor,(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
          (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k]
      rw [show fpDim k x.rep * fpDim k ((P).obj x) * (fpDim k y.rep * fpDim k ((Q).obj y)) =
        fpDim k x.rep * fpDim k y.rep * fpDim k U by rw [d]; ring,
        ← pair_sum k i j D ((P).obj x) ((Q).obj y),Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      unfold productDim
      rw [Finset.sum_mul,← unit_weight]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [orbit_weight ((products_iff k i j _).mp s.rep.property)]
      unfold D
      ring

end CatLib.FiniteFactorization
