/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:59:49 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.UnitCells
public import CatLib.TwoCategory.Modules.Relative.TensorSlices
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Pseudonaturality of relative Deligne unitors

On exterior objects the two unitors are the two original actions. The
identity and composition axioms then follow from the corresponding
identities of module lineators.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory MonoidalOpposite Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

/-- Pasting a pair of naturality squares at specified comparison objects.
The three vertical functors are denoted by `L`, `M` and `N`. -/
theorem unitCompositionApp {X Y Z A B C : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* A] [Category* B] [Category* C] (L : X ⥤ A) (M : Y ⥤ B) (N : Z ⥤ C)
    (F : A ⥤ B) (G : B ⥤ C) (J : X ⥤ Y) (K : Y ⥤ Z) (H : X ⥤ Z)
    {x : X} {y : Y} {z : Z} {a : A} {b : B} {c : C}
    (l : L.obj x ≅ a) (r : M.obj y ≅ b) (s : N.obj z ≅ c)
    (d : F.obj a ≅ b) (e : G.obj b ≅ c) (p : J.obj x ≅ y) (q : K.obj y ≅ z)
    (t : H.obj x ≅ z) (u : H.obj x ≅ K.obj (J.obj x))
    (f : M.obj (J.obj x) ⟶ F.obj (L.obj x)) (g : K ⋙ N ⟶ M ⋙ G)
    (h : N.obj (H.obj x) ⟶ G.obj (F.obj (L.obj x)))
    (hp : u.inv ≫ t.hom = K.map p.hom ≫ q.hom)
    (hf : f ≫ F.map l.hom ≫ d.hom = M.map p.hom ≫ r.hom)
    (hg : g.app y ≫ G.map r.hom ≫ e.hom = N.map q.hom ≫ s.hom)
    (hh : h ≫ G.map (F.map l.hom) ≫ G.map d.hom ≫ e.hom = N.map t.hom ≫ s.hom) :
    h = N.map u.hom ≫ g.app (J.obj x) ≫ G.map f := by
  apply (cancel_epi (N.map u.inv)).mp
  rw [← N.map_comp_assoc, Iso.inv_hom_id, N.map_id, Category.id_comp]
  apply (cancel_mono (G.map (F.map l.hom) ≫ G.map d.hom ≫ e.hom)).mp
  have nat : g.app (J.obj x) ≫ G.map (M.map p.hom) = N.map (K.map p.hom) ≫ g.app y :=
    (g.naturality p.hom).symm
  rw [Category.assoc, hh, ← N.map_comp_assoc, hp, N.map_comp, Category.assoc,
    Category.assoc, ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc f, hf, G.map_comp, Category.assoc, ← Category.assoc (g.app _), nat,
    Category.assoc, hg]

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {A B E : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    (F : A ⟶ B) (G : B ⟶ E)

section Left
local notation "I" => regular k C
local notation "T" => relativeTensor (I) A
local notation "S" => relativeTensor (I) B
local notation "U" => relativeTensor (I) E
local notation "P" => relativeTensorLeft (I) D
local notation "L" => A.relativeLeftUnitor.hom
local notation "M" => B.relativeLeftUnitor.hom
local notation "N" => E.relativeLeftUnitor.hom
local notation "n" => relativeLeftUnitorNatural

theorem leftUnit_id (A : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D) :
    ((n) (𝟙 A)).hom ≫ A.relativeLeftUnitor.hom ◁ 𝟙 (𝟙 A) =
      ((P).mapId A).hom ▷ A.relativeLeftUnitor.hom ≫
        (λ_ A.relativeLeftUnitor.hom).hom ≫ (ρ_ A.relativeLeftUnitor.hom).inv := by
  apply pure_ext (relativeTensor (I) A)
  intro (X : C) m
  let t := ((relativeTensor (I) A).tensor.obj.toFunctor.obj (X,m))
  change ((n) (𝟙 A)).hom.hom.hom.app t ≫ 𝟙 _ =
    A.relativeLeftUnitor.hom.obj.toFunctor.map (((P).mapId A).hom.hom.hom.app t) ≫ 𝟙 _ ≫ 𝟙 _
  have h := relativeLeftUnitorNatural_app (𝟙 A) X m
  change ((n) (𝟙 A)).hom.hom.hom.app t ≫ (A.relativeLeftUnitor_pure X m).hom ≫ 𝟙 _ =
    _ ≫ (A.relativeLeftUnitor_pure X m).hom at h
  simp only [Category.comp_id] at h ⊢
  rw [relativeTensorLeft_mapId_hom_app]
  exact (cancel_mono _).mp h

theorem leftUnit_comp :
    ((n) (F ≫ G)).hom ≫ (L) ◁ 𝟙 (F ≫ G) =
      ((P).mapComp F G).hom ▷ (N) ≫ (α_ _ _ _).hom ≫ (P).map F ◁ ((n) G).hom ≫
        (α_ _ _ _).inv ≫ ((n) F).hom ▷ G ≫ (α_ _ _ _).hom := by
  apply pure_ext (T)
  intro (X : C) m
  let t := (T).tensor.obj.toFunctor.obj (X,m)
  change ((n) (F ≫ G)).hom.hom.hom.app t ≫ 𝟙 _ =
    (N).obj.toFunctor.map (((P).mapComp F G).hom.hom.hom.app t) ≫ 𝟙 _ ≫
      ((n) G).hom.hom.hom.app (((P).map F).obj.toFunctor.obj t) ≫ 𝟙 _ ≫
        G.obj.toFunctor.map (((n) F).hom.hom.hom.app t) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]
  exact unitCompositionApp (L).obj.toFunctor (M).obj.toFunctor (N).obj.toFunctor
    F.obj.toFunctor G.obj.toFunctor ((P).map F).obj.toFunctor ((P).map G).obj.toFunctor
    ((P).map (F ≫ G)).obj.toFunctor
    (A.relativeLeftUnitor_pure X m) (B.relativeLeftUnitor_pure X (F.obj.toFunctor.obj m))
    (E.relativeLeftUnitor_pure X (G.obj.toFunctor.obj (F.obj.toFunctor.obj m)))
    (μₗIso F.obj.toFunctor X m).symm (μₗIso G.obj.toFunctor X (F.obj.toFunctor.obj m)).symm
    ((tensorMapSquare (T) (S) (𝟙 (I)) F).app X m)
    ((tensorMapSquare (S) (U) (𝟙 (I)) G).app X (F.obj.toFunctor.obj m))
    ((tensorMapSquare (T) (U) (𝟙 (I)) (F ≫ G)).app X m)
    ((BimoduleFunctor.forget.mapIso ((rightExactBimoduleFunctor k C D _ _).ι.mapIso
      ((P).mapComp F G))).app t)
    (((n) F).hom.hom.hom.app t) ((n) G).hom.hom.hom (((n) (F ≫ G)).hom.hom.hom.app t)
    (relativeTensorLeft_mapComp_inv_app (I) F G X m)
    (relativeLeftUnitorNatural_app F X m) (relativeLeftUnitorNatural_app G X (F.obj.toFunctor.obj m))
    (relativeLeftUnitorNatural_app (F ≫ G) X m)

end Left

section Right
local notation "I" => regular k D
local notation "T" => relativeTensor A (I)
local notation "S" => relativeTensor B (I)
local notation "U" => relativeTensor E (I)
local notation "P" => relativeTensorRight (I) C
local notation "L" => A.relativeRightUnitor.hom
local notation "M" => B.relativeRightUnitor.hom
local notation "N" => E.relativeRightUnitor.hom
local notation "n" => relativeRightUnitorNatural

theorem rightUnit_id (A : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D) :
    ((n) (𝟙 A)).hom ≫ A.relativeRightUnitor.hom ◁ 𝟙 (𝟙 A) =
      ((P).mapId A).hom ▷ A.relativeRightUnitor.hom ≫
        (λ_ A.relativeRightUnitor.hom).hom ≫ (ρ_ A.relativeRightUnitor.hom).inv := by
  apply pure_ext (relativeTensor A (I))
  intro m (X : D)
  let t := ((relativeTensor A (I)).tensor.obj.toFunctor.obj (m,X))
  change ((n) (𝟙 A)).hom.hom.hom.app t ≫ 𝟙 _ =
    A.relativeRightUnitor.hom.obj.toFunctor.map (((P).mapId A).hom.hom.hom.app t) ≫ 𝟙 _ ≫ 𝟙 _
  have h := relativeRightUnitorNatural_app (𝟙 A) m X
  change ((n) (𝟙 A)).hom.hom.hom.app t ≫ (A.relativeRightUnitor_pure m X).hom ≫ 𝟙 _ =
    _ ≫ (A.relativeRightUnitor_pure m X).hom at h
  simp only [Category.comp_id] at h ⊢
  rw [relativeTensorRight_mapId_hom_app]
  exact (cancel_mono _).mp h

theorem rightUnit_comp :
    ((n) (F ≫ G)).hom ≫ (L) ◁ 𝟙 (F ≫ G) =
      ((P).mapComp F G).hom ▷ (N) ≫ (α_ _ _ _).hom ≫ (P).map F ◁ ((n) G).hom ≫
        (α_ _ _ _).inv ≫ ((n) F).hom ▷ G ≫ (α_ _ _ _).hom := by
  apply pure_ext (T)
  intro m (X : D)
  let t := (T).tensor.obj.toFunctor.obj (m,X)
  change ((n) (F ≫ G)).hom.hom.hom.app t ≫ 𝟙 _ =
    (N).obj.toFunctor.map (((P).mapComp F G).hom.hom.hom.app t) ≫ 𝟙 _ ≫
      ((n) G).hom.hom.hom.app (((P).map F).obj.toFunctor.obj t) ≫ 𝟙 _ ≫
        G.obj.toFunctor.map (((n) F).hom.hom.hom.app t) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]
  exact unitCompositionApp (L).obj.toFunctor (M).obj.toFunctor (N).obj.toFunctor
    F.obj.toFunctor G.obj.toFunctor ((P).map F).obj.toFunctor ((P).map G).obj.toFunctor
    ((P).map (F ≫ G)).obj.toFunctor
    (A.relativeRightUnitor_pure m X) (B.relativeRightUnitor_pure (F.obj.toFunctor.obj m) X)
    (E.relativeRightUnitor_pure (G.obj.toFunctor.obj (F.obj.toFunctor.obj m)) X)
    (μₗIso F.obj.toFunctor (mop X) m).symm (μₗIso G.obj.toFunctor (mop X) (F.obj.toFunctor.obj m)).symm
    ((tensorMapSquare (T) (S) F (𝟙 (I))).app m X)
    ((tensorMapSquare (S) (U) G (𝟙 (I))).app (F.obj.toFunctor.obj m) X)
    ((tensorMapSquare (T) (U) (F ≫ G) (𝟙 (I))).app m X)
    ((BimoduleFunctor.forget.mapIso ((rightExactBimoduleFunctor k C D _ _).ι.mapIso
      ((P).mapComp F G))).app t)
    (((n) F).hom.hom.hom.app t) ((n) G).hom.hom.hom (((n) (F ≫ G)).hom.hom.hom.app t)
    (relativeTensorRight_mapComp_inv_app (I) F G m X)
    (relativeRightUnitorNatural_app F m X) (relativeRightUnitorNatural_app G (F.obj.toFunctor.obj m) X)
    (relativeRightUnitorNatural_app (F ≫ G) m X)

end Right

/-- The left unit equivalences form a pseudonatural transformation. -/
def leftUnitorTrans (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D] :
    Pseudofunctor.StrongTrans ((regular k C).relativeTensorLeft D) (Pseudofunctor.id _) where
  app X := X.relativeLeftUnitor.hom
  naturality F := relativeLeftUnitorNatural F
  naturality_naturality s := relativeLeftUnitorNatural_naturality s
  naturality_id := leftUnit_id
  naturality_comp := leftUnit_comp

/-- The right unit equivalences form a pseudonatural transformation. -/
def rightUnitorTrans (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D] :
    Pseudofunctor.StrongTrans ((regular k D).relativeTensorRight C) (Pseudofunctor.id _) where
  app X := X.relativeRightUnitor.hom
  naturality F := relativeRightUnitorNatural F
  naturality_naturality s := relativeRightUnitorNatural_naturality s
  naturality_id := rightUnit_id
  naturality_comp := rightUnit_comp

end CatLib.FiniteSemisimpleBimoduleCategory
