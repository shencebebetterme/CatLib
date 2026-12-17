/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:43:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeFrame

/-! # Fusion tree bases and opposite units under the trace pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {X Y : C} {n m : I → Type} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

namespace TreeFrame

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m)

def homEquiv (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m) : (X ⟶ Y) ≃ₗ[k] (Pairs n m → k) where
  toFun f z := a.coord k b z f
  invFun x := ∑ z, x z • a.unitMap k b z
  left_inv := a.reconstruct k hl b
  right_inv x := by
    funext z
    simp only [map_sum, map_smul,coord_unit k hl,smul_eq_mul]
    simp
  map_add' f g := funext fun z => map_add (a.coord k b z) f g
  map_smul' t f := funext fun z => map_smul (a.coord k b z) t f

def basis (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m) : Basis (Pairs n m) k (X ⟶ Y) :=
  Basis.ofEquivFun (a.homEquiv k hl b)

theorem repr (f : X ⟶ Y) (z : Pairs n m) :
    (a.basis k hl b).repr f z = a.coord k b z f :=
  Basis.ofEquivFun_repr_apply _ _ _

theorem basis_apply (z : Pairs n m) :
    a.basis k hl b z = a.unitMap k b z := by
  apply (a.basis k hl b).repr.injective
  ext t
  rw [Basis.repr_self, Finsupp.single_apply,repr,coord_unit k hl]
  simp only [eq_comm]

def opposite (z : Pairs n m) : Pairs m n := ⟨z.1,z.2.2,z.2.1⟩

theorem trace_unit (p : PivotalStructure C) (f : X ⟶ Y) (z : Pairs n m) :
    comparisonTrace k p.iso X (f ≫ b.unitMap k a (opposite z)) =
      a.coord k b z f * pivotalDimension k p (L z.1) := by
  rw [unitMap, ← Category.assoc, comparisonTrace_cyclic, ← Category.assoc]
  exact quantumTrace_comp_simple k (X := L z.1) (p.iso.app (L z.1)) (a.col z.1 z.2.1 ≫ f)
    (b.row z.1 z.2.2)

theorem trace_dual (p : PivotalStructure C) (f : X ⟶ Y) (z : Pairs n m) :
    comparisonTrace k p.iso X
      (f ≫ ((pivotalDimension k p (L z.1))⁻¹ • b.unitMap k a (opposite z))) =
      (a.basis k hl b).repr f z := by
  rw [Linear.comp_smul,map_smul,smul_eq_mul,trace_unit,repr,mul_comm _ (pivotalDimension _ _ _),
    inv_mul_cancel_left₀]
  exact simple_quantumDimension_ne_zero k (X := L z.1) (p.iso.app (L z.1))

end TreeFrame
end CatLib.Frobenius
