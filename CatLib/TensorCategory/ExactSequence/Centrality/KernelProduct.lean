/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:06:31 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coproduct
public import CatLib.TensorCategory.ExactSequence.Centrality.Convolution

/-! # The product dual to the coend coproduct in left adjoint coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open TensorExactSequence CategoryTheory Limits MonoidalCategory Category IsSumOfTensorUnits
set_option backward.isDefEq.respectTransparency false
universe u

variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {L : D ⥤ C} (a : L ⊣ F)
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)

local notation "Φ" => kernelCoordinates k a n d
local notation "U" => 𝟙_ D
local notation "P" => L.obj (U)

def readVector (v : U ⟶ F.obj (P)) : Module.Dual k (kernelHopf k a n d).val :=
  (scalar k).toLinearMap.comp ((Linear.leftComp k (U) v).comp (Φ).toLinearMap)

theorem readVector_unit (x : (kernelHopf k a n d).val) :
    readVector k a n d (a.unit.app (U)) x = Coalgebra.counit (R := k) x := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  exact ((TensorExactSequence.of_kernel n d).induced_counit k a x).symm

theorem readVector_product (v w : U ⟶ F.obj (P)) (x : (kernelHopf k a n d).val) :
    FiniteDual.pair (readVector k a n d v) (readVector k a n d w) (Coalgebra.comul x) =
      readVector k a n d (v ≫ F.map ((a.homEquiv (U) (P)).symm w)) x := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := (kernel k F).tensor_inclusion k
  let := a.isLeftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  let := L.additive_of_preservesBinaryBiproducts
  let := linear_of_right_adjoint k a
  obtain ⟨m,u,p,r,c⟩ := (TensorExactSequence.of_kernel n d).induced_comul k a
  have dec : w = ∑ j, scalar k (w ≫ p j) • u j := by
    conv_lhs => rw [← comp_id w,← r,Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← assoc,← scalar_smul k (w ≫ p j),Linear.smul_comp,id_comp,scalar_smul]
  let f := LinearAdjunction.homEquiv k a (U) (P)
  change _ = scalar k ((v ≫ F.map (f w)) ≫ Φ x)
  conv_rhs => rw [dec,map_sum,F.map_sum,Preadditive.comp_sum,Preadditive.sum_comp,map_sum]
  rw [c,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [FiniteDual.pair_tmul,map_smul,Functor.map_smul,Linear.comp_smul,Linear.smul_comp,
    map_smul,smul_eq_mul,mul_comm,assoc]
  change scalar k (w ≫ Φ ((Φ).symm (p j))) * scalar k (v ≫ Φ ((Φ).symm _)) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change _ * scalar k (v ≫ F.map (L.map (u j)) ≫ F.map (a.counit.app (P)) ≫ Φ x) = _
  rw [← F.map_comp_assoc]
  rfl

end CatLib.TensorFunctor
