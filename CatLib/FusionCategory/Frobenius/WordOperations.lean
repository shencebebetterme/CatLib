/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:31:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PackedBlock
public import CatLib.FusionCategory.Frobenius.InverseCoordinates
import Mathlib.Tactic.DeriveCountable

/-! # The mixed tensors of the word category

Keep all labels on Hom spaces, including separate occurrences of the
same color. Fixed arrows allow a countable list of structural maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory Semisimple FusionCenter Module Reynolds
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C]
    {d : FusionTree I × FusionTree I → ℕ} (base : Lattice k L d)
    (p : PivotalStructure C) (δ : k)

structure Arrow {C : Type*} [Category* C] [MonoidalCategory C] (L : I → C) where
  src : FusionTree I
  tgt : FusionTree I
  hom : src.obj L ⟶ tgt.obj L

inductive Op (I S : Type) where
  | id (x : FusionTree I)
  | comp (x y z : FusionTree I)
  | tensor (x y z t : FusionTree I)
  | trace (x y : FusionTree I)
  | inverse (x y : FusionTree I)
  | fixed (s : S)
  deriving Countable

variable (ar : S → Arrow L)

def operations : Op I S → LocalTensor d k
  | .id x => (PackedBlock.constant d (x,x) (base x x) (𝟙 _)).tensor
  | .comp x y z => (PackedBlock.bilinear d (x,y) (y,z) (x,z) (base x y) (base y z)
      (base x z) (Linear.comp (S := k) _ _ _)).tensor
  | .tensor x y z t => (PackedBlock.bilinear d (x,y) (z,t) (node x z,node y t)
      (base x y) (base z t) (base (node x z) (node y t)) (tensorHomLinear₂ k _ _ _ _)).tensor
  | .trace x y => (PackedBlock.pairing d (x,y) (y,x) (base x y) (base y x)
      ((Linear.comp (S := k) _ _ _).compr₂ (comparisonTrace k p.iso (x.obj L)))).tensor
  | .inverse x y => (PackedBlock.twoOutput d (x,y) (y,x) (base x y) (base y x)
      (δ • inversePairing p (base x y))).tensor
  | .fixed s => (PackedBlock.constant d ((ar s).src,(ar s).tgt)
      (base (ar s).src (ar s).tgt) (ar s).hom).tensor

variable (w : AbsoluteValue k ℝ≥0)
    {R T : Type} [Fintype R] [Fintype T]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

omit [IsAlgClosed k] in
theorem size_le_iff (a : Basis R k V) (x : V) :
    basisSize w a x ≤ 1 ↔ ∀ i, w (a.repr x i) ≤ 1 :=
  ⟨fun h i => (basisSize.coord w a x i).trans h,fun h => Finset.sup_le fun i _ => h i⟩

omit [IsAlgClosed k] in
theorem size_scalar (x : k) : basisSize w (Basis.singleton Unit k) x = w x := by
  simp [basisSize]

omit [IsAlgClosed k] in
theorem pairing_le (hw : IsNonarchimedean w) (a : Basis R k V) (b : Basis T k W)
    (f : V →ₗ[k] W →ₗ[k] k) (hf : ∀ i j, w (f (a i) (b j)) ≤ 1) (x : V) (y : W) :
    w (f x y) ≤ basisSize w a x * basisSize w b y := by
  rw [← size_scalar]
  exact basisSize.bilinear w hw a b _ f (by simp only [size_scalar]; exact hf) x y

end CatLib.Frobenius.FusionTree
