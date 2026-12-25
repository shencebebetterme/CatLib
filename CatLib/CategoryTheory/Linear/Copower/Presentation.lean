/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:21:08 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.Universal
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! # Presenting the copower by generators and relations

Use one copy of `X` per vector and impose the relations
`ι (r • v + w) = r • ι v + ι w`. This construction requires only
coproducts and cokernels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}

namespace Presentation
variable (V X) [HasCoproducts.{u} C] [HasCokernels C]

/-- The module relations, indexed by triples `(r, v, w)`. -/
def relations : (∐ fun _ : k × V × V => X) ⟶ (∐ fun _ : V => X) :=
  Sigma.desc (f := fun _ : k × V × V => X) fun a =>
    Sigma.ι (fun _ : V => X) (a.1 • a.2.1 + a.2.2) -
    (a.1 • Sigma.ι (fun _ : V => X) a.2.1 + Sigma.ι (fun _ : V => X) a.2.2)

def obj := cokernel (relations V X)

def gen (v : V) : X ⟶ obj V X :=
  Sigma.ι (fun _ : V => X) v ≫ cokernel.π (relations V X)

theorem relation (a : k) (v w : V) :
    gen V X (a • v + w) = a • gen V X v + gen V X w := by
  have h := Sigma.ι (fun _ : k × V × V => X) (a, v, w) ≫=
    cokernel.condition (relations V X)
  rw [← assoc] at h
  conv_lhs at h => lhs; rhs; unfold relations
  rw [Sigma.ι_comp_desc, comp_zero] at h
  simpa only [gen, Preadditive.sub_comp, Preadditive.add_comp, Linear.smul_comp, sub_eq_zero] using h

def ι : V →ₗ[k] (X ⟶ obj V X) where
  toFun := gen V X
  map_add' v w := by simpa using relation V X 1 v w
  map_smul' a v := by
    have h : gen V X 0 = 0 := by simpa using (relation V X 1 0 0).symm
    simpa [h] using relation V X a v 0

theorem universal : Universal (ι V X) := by
  intro B b
  let t := Sigma.desc (f := fun _ : V => X) (fun i => b i)
  have z : relations V X ≫ t = 0 := by
    apply Sigma.hom_ext
    rintro ⟨r, v, w⟩
    simp only [relations, t, Sigma.ι_comp_desc_assoc, Preadditive.sub_comp, Preadditive.add_comp,
      Linear.smul_comp, Sigma.ι_comp_desc, map_add, map_smul, sub_self, comp_zero]
  refine ⟨cokernel.desc _ t z, ?_, ?_⟩
  · intro v
    change (Sigma.ι (fun _ : V => X) v ≫ cokernel.π _) ≫ _ = _
    rw [assoc, cokernel.π_desc]
    exact Sigma.ι_comp_desc _ _
  · intro f hf
    apply (cancel_epi (cokernel.π (relations V X))).mp
    rw [cokernel.π_desc]
    apply Sigma.hom_ext
    intro v
    rw [← assoc]
    exact (hf v).trans (Sigma.ι_comp_desc _ _).symm

end Presentation

/-- The copower action exists in particular on any cocomplete linear
abelian category. -/
def presented (k : Type u) [CommRing k] (C : Type v) [Category.{u} C]
    [Preadditive C] [Linear k C] [HasCoproducts.{u} C] [HasCokernels C] : System k C where
  obj V X := Presentation.obj V X
  ι V X := Presentation.ι V X
  universal V X := Presentation.universal V X

end CatLib.Copower
