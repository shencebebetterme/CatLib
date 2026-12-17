/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:58:36 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Transport

/-! # Bimodule categories with chosen families of objects

A marked arrow records what a bimodule functor does to every member of a
family. A marked cell carries that description through an isomorphism of
functors. Composition and whiskering preserve the point comparisons. If
the source family detects transformations, parallel pastings agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

/-- A bimodule together with a family of distinguished objects. -/
structure MarkedFamily (k : Type u) [Field k] (I : Type*) (A B : Type (u+1))
    [Category.{u} A] [Category.{u} B] [FusionCategory k A] [FusionCategory k B] where
  base : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B
  pt : I → base.carrier

namespace MarkedFamily
variable {k : Type u} [Field k] {I : Type*} {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B]

/-- A bimodule functor carrying each chosen object to its prescribed image. -/
structure Arrow (M N : MarkedFamily k I A B) where
  map : M.base ⟶ N.base
  pt : ∀ i, map.obj.toFunctor.obj (M.pt i) ≅ N.pt i

variable {M N P Q : MarkedFamily k I A B}

/-- A bimodule isomorphism compatible with the prescribed object comparisons. -/
structure Cell (F G : Arrow M N) where
  iso : F.map ≅ G.map
  comm (i : I) : iso.hom.hom.hom.app (M.pt i) ≫ (G.pt i).hom = (F.pt i).hom

namespace Arrow

/-- The identity with identity comparison maps. -/
def id (M : MarkedFamily k I A B) : Arrow M M :=
  ⟨𝟙 M.base, fun i => Iso.refl (M.pt i)⟩

/-- Successive functors act successively on the distinguished objects. -/
def comp (F : Arrow M N) (G : Arrow N P) : Arrow M P :=
  ⟨F.map ≫ G.map, fun i => compPoint F.map G.map (F.pt i) (G.pt i)⟩

end Arrow

namespace Cell
variable {F G H : Arrow M N}

/-- Parallel cells agree at every member of the source family. -/
theorem app_eq (a b : Cell F G) (i : I) :
    a.iso.hom.hom.hom.app (M.pt i) = b.iso.hom.hom.hom.app (M.pt i) :=
  (cancel_mono (G.pt i).hom).mp ((a.comm i).trans (b.comm i).symm)

/-- Equality of cells follows from density of the source family. -/
theorem eq_of_dense (a b : Cell F G) {J : BalancedGenerators A B I M.base.carrier}
    (d : J.IsDense k) (e : ∀ i, J.obj i = M.pt i) : a.iso = b.iso := by
  apply Iso.ext
  apply hom_ext_of_dense d
  intro i
  rw [e]
  exact a.app_eq b i

def refl (F : Arrow M N) : Cell F F where
  iso := Iso.refl F.map
  comm _ := Category.id_comp _

def symm (a : Cell F G) : Cell G F where
  iso := a.iso.symm
  comm i := by
    let t := (BimoduleFunctor.forget.mapIso
      ((rightExactBimoduleFunctor k A B M.base.carrier N.base.carrier).ι.mapIso a.iso)).app (M.pt i)
    change t.inv ≫ (F.pt i).hom = _
    rw [← a.comm i]
    exact t.inv_hom_id_assoc _

def trans (a : Cell F G) (b : Cell G H) : Cell F H where
  iso := a.iso ≪≫ b.iso
  comm i := by
    change (a.iso.hom.hom.hom.app (M.pt i) ≫ b.iso.hom.hom.hom.app (M.pt i)) ≫ _ = _
    rw [Category.assoc, b.comm, a.comm]

def pre (a : Cell F G) {L : MarkedFamily k I A B} (K : Arrow L M) :
    Cell (K.comp F) (K.comp G) where
  iso := whiskerLeftIso K.map a.iso
  comm i := by
    change a.iso.hom.hom.hom.app (K.map.obj.toFunctor.obj (L.pt i)) ≫
      G.map.obj.toFunctor.map (K.pt i).hom ≫ (G.pt i).hom =
      F.map.obj.toFunctor.map (K.pt i).hom ≫ (F.pt i).hom
    rw [← a.iso.hom.hom.hom.naturality_assoc, a.comm]

def post (a : Cell F G) (K : Arrow N P) : Cell (F.comp K) (G.comp K) where
  iso := whiskerRightIso a.iso K.map
  comm i := by
    change K.map.obj.toFunctor.map (a.iso.hom.hom.hom.app (M.pt i)) ≫
      K.map.obj.toFunctor.map (G.pt i).hom ≫ (K.pt i).hom =
      K.map.obj.toFunctor.map (F.pt i).hom ≫ (K.pt i).hom
    rw [← Functor.map_comp_assoc, a.comm]

def assoc (F : Arrow M N) (G : Arrow N P) (H : Arrow P Q) :
    Cell ((F.comp G).comp H) (F.comp (G.comp H)) where
  iso := α_ F.map G.map H.map
  comm i := by
    change 𝟙 _ ≫ H.map.obj.toFunctor.map (G.map.obj.toFunctor.map (F.pt i).hom) ≫
      H.map.obj.toFunctor.map (G.pt i).hom ≫ (H.pt i).hom =
      H.map.obj.toFunctor.map (G.map.obj.toFunctor.map (F.pt i).hom ≫ (G.pt i).hom) ≫ (H.pt i).hom
    rw [Category.id_comp, Functor.map_comp, Category.assoc]

def leftUnitor (F : Arrow M N) : Cell ((Arrow.id M).comp F) F where
  iso := λ_ F.map
  comm i := by
    change 𝟙 _ ≫ (F.pt i).hom = F.map.obj.toFunctor.map (𝟙 _) ≫ (F.pt i).hom
    rw [F.map.obj.toFunctor.map_id]

def rightUnitor (F : Arrow M N) : Cell (F.comp (Arrow.id N)) F where
  iso := ρ_ F.map
  comm i := by
    change 𝟙 _ ≫ (F.pt i).hom = (F.pt i).hom ≫ 𝟙 _
    simp

end Cell
end MarkedFamily
end CatLib.FiniteSemisimpleBimoduleCategory
