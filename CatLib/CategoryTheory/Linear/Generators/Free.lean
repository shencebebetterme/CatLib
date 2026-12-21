/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:33:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Generators.Comparison
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Families of fully faithful functors with orthogonal images -/
@[expose] public section
noncomputable section
namespace CatLib.SumGenerators
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {ι M D : Type*} [Category* M] [Preadditive M] [Category* D] [Preadditive D]
    {J : ι → M} {X Y Z : M}

variable {N : Type*} [Category* N]
def objects (B : ι → N ⥤ M) (i : ι × N) := (B i.1).obj i.2

structure Free (B : ι → N ⥤ M) : Prop where
  maps (i : ι) (a b : N) : Function.Bijective (fun f : a ⟶ b => (B i).map f)
  disjoint {i j : ι} (e : i ≠ j) (a b : N) (f : (B i).obj a ⟶ (B j).obj b) : f = 0
  generates : Generates (objects B)

namespace Free
variable {B : ι → N ⥤ M} (h : Free B)
include h

theorem ext {F G : M ⥤ D} [F.Additive] {u v : F ⟶ G}
    (p : ∀ i a, u.app ((B i).obj a) = v.app ((B i).obj a)) : u = v :=
  h.generates.ext fun i => p i.1 i.2

theorem lift {F G : M ⥤ D} [F.Additive] [G.Additive] (u : ∀ i, B i ⋙ F ⟶ B i ⋙ G) :
    ∃ v : F ⟶ G, ∀ i a, v.app ((B i).obj a) = (u i).app a := by
  let f (i : ι × N) : F.obj (objects B i) ⟶ G.obj (objects B i) := (u i.1).app i.2
  have t (i j : ι × N) (a : objects B i ⟶ objects B j) :
      F.map a ≫ f j = f i ≫ G.map a := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    by_cases e : i = j
    · subst j
      obtain ⟨b,rfl⟩ := (h.maps i x y).surjective a
      exact (u i).naturality b
    · rw [h.disjoint e x y a,F.map_zero,G.map_zero,zero_comp,comp_zero]
  exact ⟨h.generates.extend f t,fun i a => h.generates.extend_app f t (i,a)⟩

variable [Preadditive N] (k : Type*) [Field k] [Linear k N] [Linear k M] [Linear k D]
    [∀ i, (B i).Additive] [∀ i, (B i).Linear k]
    (V : ι → N ⥤ D) [∀ i, (V i).Additive] [∀ i, (V i).Linear k]

def lin (i : ι) (x y : N) : (x ⟶ y) ≃ₗ[k] ((B i).obj x ⟶ (B i).obj y) :=
  LinearEquiv.ofBijective ((B i).mapLinearMap k) (h.maps i x y)

open scoped Classical

def onHom (a b : ι × N) :
    (objects B a ⟶ objects B b) →ₗ[k] (objects V a ⟶ objects V b) := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_cases e : i = j
  · subst j
    exact ((V i).mapLinearMap k).comp (h.lin k i x y).symm.toLinearMap
  · exact 0

theorem onHom_map (i : ι) {x y : N} (f : x ⟶ y) :
    h.onHom k V (i,x) (i,y) ((B i).map f) = (V i).map f := by
  simp only [onHom]
  change (V i).map ((h.lin k i x y).symm (h.lin k i x y f)) = _
  rw [LinearEquiv.symm_apply_apply]

def data : Data k (objects B) (objects V) where
  map := h.onHom k V
  id := by
    rintro ⟨i,x⟩
    have t := h.onHom_map k V i (𝟙 x)
    erw [(B i).map_id,(V i).map_id] at t
    exact t
  comp := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ f g
    by_cases a : i = j
    · subst j
      by_cases b : i = l
      · subst l
        obtain ⟨u,rfl⟩ := (h.maps i x y).surjective f
        obtain ⟨v,rfl⟩ := (h.maps i y z).surjective g
        erw [← Functor.map_comp,onHom_map,onHom_map,onHom_map,Functor.map_comp]
      · rw [h.disjoint b y z g,comp_zero,map_zero,map_zero,comp_zero]
    · rw [h.disjoint a x y f,zero_comp,map_zero,map_zero,zero_comp]

theorem extend [HasFiniteBiproducts D] :
    ∃ F : M ⥤ D, F.Additive ∧ F.Linear k ∧ ∀ i, Nonempty (B i ⋙ F ≅ V i) := by
  let A := h.data k V
  refine ⟨A.extension h.generates,inferInstance,inferInstance,fun i =>
    ⟨NatIso.ofComponents (fun x => A.compare h.generates (i,x)) ?_⟩⟩
  intro x y f
  have e := A.natural h.generates (i,x) (i,y) ((B i).map f)
  change _ = _ ≫ h.onHom k V (i,x) (i,y) ((B i).map f) at e
  rw [onHom_map] at e
  exact e

end Free
end CatLib.SumGenerators
