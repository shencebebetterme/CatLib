/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:44:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightProjector
public import CatLib.HopfAlgebra.FiniteModuleRep.Abelian

/-! # Integrally graded modules over the specialized quantum group

At a root of unity the torus eigenvalues alone do not recover a weight.
We require intertwiners to preserve integral weights. A basis witnesses
the grading, but a morphism need not send basis vectors to basis vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] {D : Datum k ι}

/-- A finite-dimensional specialized representation with an integral grading. -/
structure WeightModule (D : Datum k ι) where
  obj : FiniteModuleRep k (Specialized D)
  Index : Type u
  p : WeightBasis D obj Index

namespace WeightModule

/-- The subspace of intertwiners commuting with all integral weight projections. -/
def homSubmodule (X Y : WeightModule D) : Submodule k (X.obj ⟶ Y.obj) where
  carrier := {f | ∀ a, f.hom ≫ ModuleCat.ofHom (Y.p.proj a) =
    ModuleCat.ofHom (X.p.proj a) ≫ f.hom}
  zero_mem' a := by simp
  add_mem' {f g} hf hg a := by simp [Preadditive.add_comp, Preadditive.comp_add, hf a, hg a]
  smul_mem' r f hf a := by simp [Linear.smul_comp, Linear.comp_smul, hf a]

instance : Category.{u} (WeightModule D) where
  Hom X Y := ↥(homSubmodule X Y)
  id X := ⟨𝟙 X.obj, fun a => by simp⟩
  comp f g := ⟨f.val ≫ g.val, fun a => by
    rw [FiniteModuleRep.comp_hom, Category.assoc, g.property a, ← Category.assoc,
      f.property a, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc ..)

variable {X Y Z : WeightModule D}

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.val = g.val) : f = g := Subtype.ext h

theorem comm (f : X ⟶ Y) (a : ι → ℤ) :
    f.val.hom ≫ ModuleCat.ofHom (Y.p.proj a) = ModuleCat.ofHom (X.p.proj a) ≫ f.val.hom :=
  f.property a

@[simp] theorem id_val (X : WeightModule D) : (𝟙 X : X ⟶ X).val = 𝟙 X.obj := rfl
@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).val = f.val ≫ g.val := rfl

/-- Forget only the grading. -/
def forget (D : Datum k ι) : WeightModule D ⥤ FiniteModuleRep k (Specialized D) where
  obj X := X.obj
  map f := f.val

instance : (forget D).Faithful where
  map_injective h := hom_ext h

instance : Preadditive (WeightModule D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(homSubmodule X Y))
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.val g.val h.val)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.val g.val h.val)

instance : (forget D).Additive where
  map_add := by intros; rfl

instance : Linear k (WeightModule D) where
  homModule X Y := inferInstanceAs (Module k ↥(homSubmodule X Y))
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.val g.val)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.val r g.val)

instance : (forget D).Linear k where
  map_smul := by intros; rfl

instance (X Y : WeightModule D) : FiniteDimensional k (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional k ↥(homSubmodule X Y))

/-- An invertible module map preserving weights has a weight-preserving inverse. -/
def isoMk (e : X.obj ≅ Y.obj) (h : e.hom ∈ homSubmodule X Y) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun a => by
    have he : e.hom.hom ≫ e.inv.hom = 𝟙 _ := congrArg FiniteModuleRep.Hom.hom e.hom_inv_id
    have he' : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg FiniteModuleRep.Hom.hom e.inv_hom_id
    have c := congrArg (fun g => e.inv.hom ≫ g ≫ e.inv.hom) (h a)
    simpa only [← Category.assoc, he', Category.id_comp, Category.assoc _ e.hom.hom,
      he, Category.comp_id] using c.symm⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

instance : (forget D).ReflectsIsomorphisms where
  reflects f hf := by
    let : IsIso f.val := hf
    exact (isoMk (asIso f.val) f.property).isIso_hom

/-- Commuting with weight projections is equivalent to a support condition
on the matrix in any two homogeneous bases. -/
theorem mem_iff (f : X.obj ⟶ Y.obj) : f ∈ homSubmodule X Y ↔ X.p.Preserves Y.p f := by
  constructor
  · intro h i j hn
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h (X.p.degree i))) (X.p.basis i)
    change Y.p.proj _ (f.hom.hom _) = f.hom.hom (X.p.proj _ _) at e
    rw [WeightBasis.proj_basis, ite_eq_left rfl] at e
    by_contra hne
    have c := Y.p.proj_repr (X.p.degree i) (f.hom.hom (X.p.basis i)) j
    rw [e, ite_eq_right hne] at c
    exact hn c
  · intro h a
    apply ModuleCat.hom_ext
    apply X.p.basis.ext
    intro i
    change Y.p.proj a (f.hom.hom _) = f.hom.hom (X.p.proj a _)
    rw [WeightBasis.proj_basis]
    apply Y.p.basis.ext_elem
    intro j
    rw [WeightBasis.proj_repr]
    by_cases he : Y.p.basis.repr (f.hom.hom (X.p.basis i)) j = 0
    · split <;> split <;> simp_all only [map_zero, Finsupp.zero_apply]
    · rw [h i j he]
      split <;> simp

theorem preserves (f : X ⟶ Y) : X.p.Preserves Y.p f.val := (mem_iff f.val).mp f.property

/-- Bundle a weight-preserving representation map. -/
def homMk (f : X.obj ⟶ Y.obj) (h : X.p.Preserves Y.p f) : X ⟶ Y :=
  ⟨f, (mem_iff f).mpr h⟩

end WeightModule
end CatLib.QuantumGroup.Lusztig
