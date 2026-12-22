/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:58:25 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.CategoryTheory.Abelian.BalancedTensorObject

/-! # Internal Hom from a finite representation to an object with operators -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Preadditive
variable {k : Type u} [Field k] {H : Type u} [Ring H] [Algebra k H]
  {D : Type*} [Category* D] [Abelian D] [Linear k D]

structure Points (V : FiniteModuleRep k H) {X : D} (a : H →ₗ[k] (X ⟶ X)) where
  obj : D
  eval : V.V →ₗ[k] (obj ⟶ X)
  comm (h : H) (v : V.V) : eval (V.ρ h v) = eval v ≫ a h
  universal {Y : D} (b : V.V →ₗ[k] (Y ⟶ X)) (hb : ∀ h v, b (V.ρ h v) = b v ≫ a h) :
    ∃! g : Y ⟶ obj, ∀ v, g ≫ eval v = b v

variable (V : FiniteModuleRep k H) {X : D} (a : H →ₗ[k] (X ⟶ X))

def points [FiniteDimensional k H] : Points V a := by
  let I := Fin (Module.finrank k V.V)
  let J := Fin (Module.finrank k H)
  let b := Module.finBasis k V.V
  let d := Module.finBasis k H
  let W (_ : I) := X
  let t : V.V →ₗ[k] (⨁ W ⟶ X) := b.constr k (biproduct.π W)
  have ht (i : I) : t (b i) = biproduct.π W i := b.constr_basis k _ i
  let r (j : J × I) := t (V.ρ (d j.1) (b j.2)) - t (b j.2) ≫ a (d j.1)
  let R := biproduct.lift (f := fun _ : J × I => X) r
  let m := kernel.ι R
  let e := (Linear.leftComp k X m).comp t
  have comm (h : H) (x : V.V) : e (V.ρ h x) = e x ≫ a h := by
    have base (j : J) : e.comp (V.ρ (d j)) = (Linear.rightComp k _ (a (d j))).comp e := by
      apply b.ext
      intro i
      have rel : m ≫ r (j,i) = 0 := by
        rw [← biproduct.lift_π r (j,i)]
        exact (assoc m R _).symm.trans (by simp [m])
      change m ≫ t (V.ρ (d j) (b i)) = (m ≫ t (b i)) ≫ a (d j)
      rw [assoc,← sub_eq_zero,← comp_sub]
      exact rel
    have eq : e.comp (FiniteModuleRep.eval V x) = (Linear.leftComp k X (e x)).comp a := by
      apply d.ext
      intro j
      exact LinearMap.congr_fun (base j) x
    exact LinearMap.congr_fun eq h
  refine ⟨_,e,comm,?_⟩
  intro Y f hf
  let g := biproduct.lift (f := W) (fun i => f (b i))
  have hg : (Linear.leftComp k X g).comp t = f := by
    apply b.ext
    intro i
    change g ≫ t (b i) = _
    rw [ht,biproduct.lift_π]
  have z (x : V.V) : g ≫ t x = f x := LinearMap.congr_fun hg x
  have zero : g ≫ R = 0 := by
    apply biproduct.hom_ext
    intro j
    rw [assoc,biproduct.lift_π,zero_comp]
    unfold r
    rw [comp_sub,← assoc,z,z,hf,sub_self]
  refine ⟨kernel.lift R g zero,fun x => ?_,fun l hl => ?_⟩
  · change _ ≫ kernel.ι R ≫ t x = _
    rw [kernel.lift_ι_assoc,z]
  · apply (cancel_mono (kernel.ι R)).mp
    rw [kernel.lift_ι]
    apply biproduct.hom_ext
    intro i
    rw [assoc,biproduct.lift_π,← ht]
    exact hl (b i)

end SchemeAction
end CatLib