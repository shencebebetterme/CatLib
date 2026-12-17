/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Super.Representation
public import CatLib.TensorCategory.CoendReconstruction.Antipode
public import CatLib.TensorCategory.CoendReconstruction.SingleCoefficient

/-! # The character of the parity automorphism on the ordinary coend

Left translation acts on the covector index and right translation
on the vector index. In particular, the adjoint involution records
the sum of the two parities.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open Tannaka WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Additive] [HasCoend (bifunctor F)]
local notation "Q" => Coend F

/-- The point of the ordinary coend defined by a tensor automorphism. -/
def tensorCharacter (z : TensorAut F) : (Q) →ₐ[k] k := by
  let a := z.asIso.hom.hom
  let l := evaluate F (CategoryTheory.End.of a)
  refine AlgHom.ofLinearMap l ?_ ?_
  · have e : ε F ≫ a.app (𝟙_ C) = ε F := z.asIso.hom.isMonoidal.unit
    have b := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (1:k)
    have c := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.ε_η F)) (1:k)
    unfold l
    rw [one_eq_coeff,evaluate_coeff]
    exact (congrArg (η F).hom b).trans c
  · intro v w
    obtain ⟨X,φ,x,rfl⟩ := exists_coeff F v
    obtain ⟨Y,ψ,y,rfl⟩ := exists_coeff F w
    have e : μ F X Y ≫ a.app (X ⊗ Y) = (a.app X ⊗ₘ a.app Y) ≫ μ F X Y :=
      z.asIso.hom.isMonoidal.tensor X Y
    have b : (a.app (X ⊗ Y)).hom ((μ F X Y).hom (x ⊗ₜ[k] y)) =
        (μ F X Y).hom ((a.app X).hom x ⊗ₜ[k] (a.app Y).hom y) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (x ⊗ₜ[k] y)
    unfold l
    rw [coeff_mul_coeff,evaluate_coeff,evaluate_coeff,evaluate_coeff]
    exact (congrArg (tensorForm F X Y φ ψ) b).trans (tensorForm_apply _ _ _ _ _ _ _)

variable [∀ X, FiniteDimensional k (F.obj X)] [RightRigidCategory C]

omit [Abelian C] [F.Additive] in
theorem evaluate_product (a b : CategoryTheory.End F) :
    toConv (evaluate F a) * toConv (evaluate F b) = toConv (evaluate F (a*b)) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  rw [← QuantumDouble.pair_comul k (Q)]
  exact pair_comul a b x

variable {z : TensorAut F}

def parityCharacter (hz : z * z = 1) : ParityCharacter k (Q) where
  point := tensorCharacter z
  square := by
    let a := CategoryTheory.End.of z.asIso.hom.hom
    have e : a * a = 1 :=
      congrArg (fun u : TensorAut F => CategoryTheory.End.of u.asIso.hom.hom) hz
    change toConv (evaluate F a) * toConv (evaluate F a) = _
    rw [evaluate_product,e]
    rfl

variable (hz : z * z = 1)
local notation "Z" => parityCharacter hz

theorem left_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    (Z).left (coeff F X φ x) =
      coeff F X (φ.comp (z.asIso.hom.hom.app X).hom) x := by
  apply evaluate_ext F
  intro a
  let b := CategoryTheory.End.of z.asIso.hom.hom
  have e := (Z).dual_left (toConv (evaluate F a)) (coeff F X φ x)
  change evaluate F a _ = (toConv (evaluate F b) * toConv (evaluate F a)).ofConv _ at e
  rw [e,evaluate_product,ofConv_toConv,evaluate_coeff,evaluate_coeff]
  rfl

theorem right_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    (Z).right (coeff F X φ x) =
      coeff F X φ ((z.asIso.hom.hom.app X).hom x) := by
  apply evaluate_ext F
  intro a
  let b := CategoryTheory.End.of z.asIso.hom.hom
  have e := (Z).dual_right (toConv (evaluate F a)) (coeff F X φ x)
  change evaluate F a _ = (toConv (evaluate F a) * toConv (evaluate F b)).ofConv _ at e
  rw [e,evaluate_product,ofConv_toConv,evaluate_coeff,evaluate_coeff]
  rfl

end CatLib.MatrixCoefficient
