/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:41:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Interchange
public import CatLib.HopfAlgebra.Indicators.Sweedler

/-! # Categorical contraction agrees with the partial trace -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid repFiniteTensor

open Module
variable (X W : FiniteModuleRep k H)

theorem insert_apply (x : X.V) :
    (insertBlock k W X).hom.hom x =
      let b := Basis.ofVectorSpace k W.V
      ∑ i, b.coord i ⊗ₜ[k] (b i ⊗ₜ[k] x) := by
  let S := finite_antipode_bijective k H
  let := inverseExactPairing S W
  change TensorProduct.assoc k (Dual k W.V) W.V X.V
    ((η_ (inverseDual S W) W).hom.hom (1 : k) ⊗ₜ[k] x) = _
  rw [inverseCoevaluation_apply, coevaluation_apply_one]
  simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul]

theorem remove_apply (t : X.V ⊗[k] W.V) (p : Dual k W.V) :
    (removeBlock k W X).hom.hom (t ⊗ₜ[k] p) = slice k X.V W.V p t := by
  induction t with
  | tmul => rfl
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)}
  (a : Center.forget _ ⊣ I) (D : FiniteModuleRep k H)

variable (d : D.V ≃ₗ[k] k) [IsAlgClosed k] (h : IsTensorInvertible D) (v : Normalization k a D)

private theorem term_apply (g : W ⊗ X ⟶ X ⊗ W) (x : X.V) (w : W.V) (p : Dual k W.V) :
    (interchange k a h v.invariant (W ⊗ X) (ᘁW) ≫
      (g ▷ (ᘁW : FiniteModuleRep k H)) ▷ D ≫ removeBlock k W X ▷ D).hom.hom
        (p ⊗ₜ[k] (w ⊗ₜ[k] x)) =
      slice k X.V W.V p (strand k H X W g (element k H a D d v) x w) ⊗ₜ[k] d.symm 1 := by
  let L := (g ▷ (ᘁW : FiniteModuleRep k H)) ▷ D ≫ removeBlock k W X ▷ D
  refine (congrArg L.hom.hom (interchange_apply k H a D d h v (W ⊗ X) (ᘁW) (w ⊗ₜ[k] x) p)).trans ?_
  change (removeBlock k W X).hom.hom
    (g.hom.hom ((W ⊗ X).ρ (element k H a D d v) (w ⊗ₜ[k] x)) ⊗ₜ[k] p) ⊗ₜ[k] d.symm 1 = _
  rw [remove_apply, g.comm]
  rfl

theorem contract_apply (g : W ⊗ X ⟶ X ⊗ W) (x : X.V) :
    (contract k a h v.invariant g).hom.hom x =
      (operator k H X W g).ofConv (element k H a D d v) x ⊗ₜ[k] d.symm 1 := by
  let b := Basis.ofVectorSpace k W.V
  let F := interchange k a h v.invariant (W ⊗ X) (ᘁW) ≫
      (g ▷ (ᘁW : FiniteModuleRep k H)) ▷ D ≫ removeBlock k W X ▷ D
  refine (congrArg F.hom.hom (insert_apply k H X W x)).trans ?_
  refine Eq.trans (map_sum F.hom.hom _ _) ?_
  have e := congrArg (fun z => z ⊗ₜ[k] d.symm 1)
    (close_basis k X.V W.V b (strand k H X W g (element k H a D d v) x))
  rw [TensorProduct.sum_tmul] at e
  exact (Finset.sum_congr rfl fun i _ => term_apply k H X W a D d h v g x (b i) (b.coord i)).trans e.symm

end CatLib.HopfIndicator
