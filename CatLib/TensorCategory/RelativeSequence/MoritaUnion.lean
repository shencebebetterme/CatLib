/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-20 00:18:10 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MoritaIndexImage
public import CatLib.TensorCategory.RelativeSequence.MoritaIndexReflection

/-! # The disjoint union of extension classes is Morita invariant -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.KernelModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear

open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A B R : Type v}
    [Category.{v} A] [Category.{v} B] [Category.{v} R]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    [MonoidalLeftAction A R] [LinearModuleCategory A R k]
    (e : MoritaDualEquivalence (C := A) (D := B) k R)
    (ex : IsExactModuleAction A R)

local notation "D₀" => (DualModuleCategory A R k)ᴹᵒᵖ
local notation "r₀" => e.reverseEquivalence.inverse

open DualModel
attribute [local instance] RightExactModuleFunctor.abelian
set_option maxHeartbeats 3800000

/-- The index permutation and the correspondence on the chosen
representatives. -/
def indexMap (i : Index k A) : Index k B :=
  (image_exists e ex i.out).choose.classOf

theorem index_sends (i : Index k A) :
    Sends (M := i.out.carrier) (L := (indexMap e ex i).out.carrier) e :=
  sends_of_class e (P := i.out) (L := (image_exists e ex i.out).choose)
    (L' := (indexMap e ex i).out) (image_exists e ex i.out).choose_spec
    (Quotient.out_eq (indexMap e ex i)).symm

theorem index_bijective : Function.Bijective (indexMap e ex) := by
  have rA (i : Index k A) : i.out.classOf = i := Quotient.out_eq i
  have rB (i : Index k B) : i.out.classOf = i := Quotient.out_eq i
  constructor
  · intro i j h
    have u := (class_iff e ex (index_sends e ex i) (index_sends e ex j)).mpr
      (by rw [rB,rB,h])
    rwa [rA,rA] at u
  · intro j
    obtain ⟨P,w⟩ := preimage_exists e ex j.out
    refine ⟨P.classOf,?_⟩
    have u := (class_iff e ex (index_sends e ex P.classOf) w).mp (rA P.classOf)
    rwa [rB,rB] at u

def indexEquiv : Index k A ≃ Index k B :=
  Equiv.ofBijective (indexMap e ex) (index_bijective e ex)

variable (C : Type v) [Category.{v} C] [FiniteTensorCategory k C]

/-- Etingof–Gelaki Proposition 4.2(i), disjoint union over all
equivalence classes of nonzero exact indecomposable modules. -/
def totalEquiv : Total k C A ≃ Total k C B :=
  Equiv.sigmaCongr (indexEquiv e ex) fun i =>
    let P := i.out
    let L := (indexMap e ex i).out
    Extension.morita_classes e ex e.exists_nonzero
      P.transitive L.transitive P.nonzero L.nonzero
      (P.product C).tensor (L.product C).tensor (index_sends e ex i)

theorem totalEquiv_index (X : Total k C A) :
    (totalEquiv e ex C X).1 = indexEquiv e ex X.1 := rfl

end CatLib.RelativeSequence.KernelModule
