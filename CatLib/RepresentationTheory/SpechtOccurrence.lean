/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:46:42 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBranching
public import CatLib.RepresentationTheory.SpechtClassification

/-! # Specht constituents of the permutation tensor powers

A map from the Specht left ideal is determined by the image of its
generating projector. Conversely any vector with nonzero projection
gives a nonzero map by multiplying it by the elements of the ideal.
This connects the simultaneous projector calculation with `FDRep`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open CategoryTheory Equiv FiniteGroupRepresentations PartitionDiagram
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (k : Type) [Field k] [CharZero k] {n r : ℕ} (p : Nat.Partition n)
local notation "G" => Perm (Fin n)
local notation "F" => modules k (G)

abbrev colorRep (k : Type) [Field k] (n r : ℕ) := FDRep.of (colorAction k n (Fin r))

def generatorVector : representation k p :=
  (moduleIso k p).inv (generator k p)

theorem generatorVector_ne_zero : generatorVector k p ≠ 0 := by
  intro h
  have e := congrArg ((moduleIso k p).hom) h
  have id := congrArg (fun a => ModuleCat.Hom.hom a (generator k p)) (moduleIso k p).inv_hom_id
  exact generator_ne_zero k p (id.symm.trans (e.trans (map_zero _)))

theorem image_fixed (f : representation k p ⟶ colorRep k n r) :
    colors k n r (projector k p) (f.hom.hom (generatorVector k p)) =
      f.hom.hom (generatorVector k p) := by
  let g := ((moduleIso k p).inv ≫ (F).map f).hom
  have e := g.map_smul (projector k p) (generator k p)
  rw [generator_fixed] at e
  exact congrArg (colorAction k n (Fin r)).asModuleEquiv e.symm

theorem image_ne_zero (f : representation k p ⟶ colorRep k n r) (hf : f ≠ 0) :
    f.hom.hom (generatorVector k p) ≠ 0 := by
  intro h
  let g := ((moduleIso k p).inv ≫ (F).map f).hom
  have he : g (generator k p) = 0 := h
  apply hf
  apply (F).map_injective
  rw [Functor.map_zero]
  apply (cancel_epi (moduleIso k p).inv).mp
  rw [Limits.comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp x.property
  have eq : a • generator k p = x := Subtype.ext ha
  change g x = 0
  rw [← eq,map_smul,he,smul_zero]

theorem colors_vanish (h : r < depth p) (f : representation k p ⟶ FDRep.of (colorAction k n (Fin r))) :
    f = 0 := by
  by_contra ne
  apply image_ne_zero k p f ne
  rw [← image_fixed k p f,colors_eq_zero k p h,LinearMap.zero_apply]

theorem colors_occurs :
    ∃ f : representation k p ⟶ FDRep.of (colorAction k n (Fin (depth p))), f ≠ 0 := by
  let t := colorAction k n (Fin (depth p))
  have hn : colors k n (depth p) (projector k p) ≠ 0 := by
    intro h
    exact joint_ne_zero_tail k p (by rw [joint,h,zero_mul])
  obtain ⟨v,hv⟩ : ∃ v, colors k n (depth p) (projector k p) v ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  let φ : ModuleCat.of k[G] (space k p) ⟶ (F).obj (FDRep.of t) :=
    ModuleCat.ofHom ((LinearMap.id.smulRight (t.asModuleEquiv.symm v) :
      k[G] →ₗ[k[G]] t.asModule).comp (space k p).subtype)
  have ne : φ ≠ 0 := by
    intro h
    apply hv
    have eq := congrArg (fun a => ModuleCat.Hom.hom a (generator k p)) h
    exact congrArg t.asModuleEquiv eq
  refine ⟨(F).preimage ((moduleIso k p).hom ≫ φ),fun h => ne ?_⟩
  apply (cancel_epi (moduleIso k p).hom).mp
  have eq := congrArg (F).map h
  rw [Functor.map_preimage,Functor.map_zero] at eq
  rw [Limits.comp_zero]
  exact eq

theorem tail_of_fixed (q : Nat.Partition (depth p))
    (f : representation k p ⟶ FDRep.of (colorAction k n (Fin (depth p)))) (hf : f ≠ 0)
    (e : ∀ x, places k n (depth p) (projector k q) (f.hom.hom x) = f.hom.hom x) :
    q = tail p := by
  apply (joint_ne_zero_iff k p q).mp
  intro h
  have eq : joint k p q (f.hom.hom (generatorVector k p)) = f.hom.hom (generatorVector k p) := by
    rw [joint,Module.End.mul_apply,e,image_fixed]
  rw [h,LinearMap.zero_apply] at eq
  exact image_ne_zero k p f hf eq.symm

end CatLib.Specht
