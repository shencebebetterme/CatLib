/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:17:28 +08:00
-/
module

public import CatLib.FusionCategory.Braid.BlockValue
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.Modular.MugerNondegeneracy
public import Mathlib.Algebra.Group.Shrink

/-! # Simple labels and their nonsingular monodromy pairing -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k A C : Type*} [Field k] [IsAlgClosed k] [CommGroup A]
    [Category* C] [BraidedFusionCategory k C]

open PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts

structure Labels (k C A : Type*) [Field k] [IsAlgClosed k] [Category* C]
    [BraidedFusionCategory k C] [CommGroup A] where
  e : A ≃ SimpleClass C
  mul (i j : A) : Nonempty ((e i).rep ⊗ (e j).rep ≅ (e (i*j)).rep)
  b : A →* A →* kˣ
  spec (i j : A) : ScalarMonodromy (b i j) (e i).rep (e j).rep
  sep (i j : A) : (∀ l, b i l = b j l) → i = j

def pointedLabels (h : IsPointedTensorCategory (C := C)) (nd : IsMugerNondegenerate C)
    (u : A ≃* (Skeleton C)ˣ) : Labels k C A := by
  let := FusionCategory.simpleUnit (C := C) k
  let e := u.toEquiv.trans (simpleClassEquivTensorUnits h).symm
  have val (i : A) : toSkeleton (e i).rep = (u i).val := by
    rw [← simpleClassEquivTensorUnits_val h]
    simp [e]
  let s := hasScalarEnd_unit k (C := C)
  let b : A →* A →* kˣ := MonoidHom.mk' (fun i =>
    MonoidHom.mk' (fun j => monodromy s (u i) (u j)) (fun j l => by
      rw [map_mul,monodromy_comm,monodromy_mul,monodromy_comm s (u j),
        monodromy_comm s (u l)])) (fun i j => by
          ext l : 1
          exact (congrArg (fun x => monodromy s x (u l)) (map_mul u i j)).trans
            (monodromy_mul s _ _ _))
  have spec (i j : A) : ScalarMonodromy (b i j) (e i).rep (e j).rep := by
    have iso (x : A) : (e x).rep ≅ rep (u x) :=
      (toSkeleton_eq_toSkeleton_iff.mp ((val x).trans (toSkeleton_fromSkeleton_obj _).symm)).some
    have m : ScalarMonodromy (b i j) (rep (u i)) (rep (u j)) := monodromy_spec s _ _
    let : IsIso (rep (u i) ◁ (iso j).hom) := inferInstanceAs
      (IsIso ((tensorLeft _).map (iso j).hom))
    let : IsIso ((e j).rep ◁ (iso i).hom) := inferInstanceAs
      (IsIso ((tensorLeft _).map (iso i).hom))
    exact ((m.of_mono_right (iso j).hom).symm.of_mono_right (iso i).hom).symm
  refine ⟨e,fun i j => toSkeleton_eq_toSkeleton_iff.mp ?_,b,spec,?_⟩
  · rw [Skeleton.toSkeleton_tensorObj,val,val,val,map_mul,Units.val_mul]
  intro i j eq
  have rad := (isMugerNondegenerate_iff k).mp nd (e (i/j)) (by
    intro x
    obtain ⟨l,rfl⟩ := e.surjective x
    have a := spec (i/j) l
    rw [map_div,MonoidHom.div_apply,eq,div_self'] at a
    exact ScalarMonodromy.one_iff.mp a)
  apply div_eq_one.mp
  apply u.injective
  apply Units.ext
  rw [← val,rad,map_one,Units.val_one,Skeleton.one_eq]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso k⟩

end CatLib.DiagonalBraid
