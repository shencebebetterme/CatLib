/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:49:44 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Density

/-! # Transport of generating arrows along comparisons of bimodule functors

Each point comparison identifies the image of a pure tensor with the pure
tensor in a different bracketing. Transport of arrows and of the outer
action maps is compositional. Two paths transporting the same generating
arrows and the same actions admit a unique comparison on the whole product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N P : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    (F : M ⟶ N) (G : N ⟶ P)
    {m m' m'' : M.carrier} {n n' n'' : N.carrier} {p p' : P.carrier}
    (a : F.obj.toFunctor.obj m ≅ n) (b : F.obj.toFunctor.obj m' ≅ n')

/-- A square expressing transport of an arrow through two point comparisons. -/
def Transports (f : m ⟶ m') (g : n ⟶ n') : Prop :=
  F.obj.toFunctor.map f ≫ b.hom = a.hom ≫ g

/-- Compose the comparisons of two successive changes of bracketing. -/
def compPoint (c : G.obj.toFunctor.obj n ≅ p) :
    (F ≫ G).obj.toFunctor.obj m ≅ p :=
  G.obj.toFunctor.mapIso a ≪≫ c

variable {F G a b} {f : m ⟶ m'} {g : n ⟶ n'} {h : p ⟶ p'}
    {c : G.obj.toFunctor.obj n ≅ p} {d : G.obj.toFunctor.obj n' ≅ p'}

theorem Transports.id (f : m ⟶ m') :
    Transports (𝟙 M) (Iso.refl m) (Iso.refl m') f f := by
  change f ≫ 𝟙 _ = 𝟙 _ ≫ f
  simp

theorem Transports.refl (a : F.obj.toFunctor.obj m ≅ n) :
    Transports F a a (𝟙 _) (𝟙 _) := by
  unfold Transports
  simp

/-- Composing two arrows is compatible with their transport. -/
theorem Transports.comp {e : F.obj.toFunctor.obj m'' ≅ n''}
    {f' : m' ⟶ m''} {g' : n' ⟶ n''} (u : Transports F a b f g) (v : Transports F b e f' g') :
    Transports F a e (f ≫ f') (g ≫ g') := by
  unfold Transports at *
  rw [Functor.map_comp, Category.assoc, v, ← Category.assoc, u, Category.assoc]

/-- Transport along successive changes of bracketing. -/
theorem Transports.trans (u : Transports F a b f g) (v : Transports G c d g h) :
    Transports (F ≫ G) (compPoint F G a c) (compPoint F G b d) f h := by
  unfold Transports at *
  change G.obj.toFunctor.map (F.obj.toFunctor.map f) ≫ G.obj.toFunctor.map b.hom ≫ d.hom =
    (G.obj.toFunctor.map a.hom ≫ c.hom) ≫ h
  rw [← Functor.map_comp_assoc, u, Functor.map_comp, Category.assoc, v, Category.assoc]

/-- Cancel the common destination of two transported arrows. -/
theorem Transports.compare {H : M ⟶ N} {s : H.obj.toFunctor.obj m ≅ n}
    {t : H.obj.toFunctor.obj m' ≅ n'} (u : Transports F a b f g) (v : Transports H s t f g) :
    F.obj.toFunctor.map f ≫ (b ≪≫ t.symm).hom = (a ≪≫ s.symm).hom ≫ H.obj.toFunctor.map f := by
  unfold Transports at *
  apply (cancel_mono t.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    v, Iso.inv_hom_id_assoc, u]

section
variable {A : Type*} [Category* A] [MonoidalCategory A]
  [MonoidalLeftAction A M.carrier] [MonoidalLeftAction A N.carrier] [MonoidalLeftAction A P.carrier]
  [F.obj.toFunctor.LeftLinear A] [G.obj.toFunctor.LeftLinear A] {x : A}

/-- Transport an outer action together with a reindexing of the pure tensors. -/
def TransportsAction (F : M ⟶ N) [F.obj.toFunctor.LeftLinear A] (x : A)
    (a : F.obj.toFunctor.obj m ≅ n) (b : F.obj.toFunctor.obj m' ≅ n')
    (f : x ⊙ₗ m ⟶ m') (g : x ⊙ₗ n ⟶ n') : Prop :=
  μₗ F.obj.toFunctor x m ≫ F.obj.toFunctor.map f ≫ b.hom = x ⊴ₗ a.hom ≫ g

variable {u : x ⊙ₗ m ⟶ m'} {w : x ⊙ₗ n ⟶ n'} {z : x ⊙ₗ p ⟶ p'}

theorem TransportsAction.comp {e : F.obj.toFunctor.obj m'' ≅ n''}
    {f' : m' ⟶ m''} {g' : n' ⟶ n''}
    (l : TransportsAction F x a b u w) (r : Transports F b e f' g') :
    TransportsAction F x a e (u ≫ f') (w ≫ g') := by
  unfold TransportsAction at *
  unfold Transports at r
  rw [Functor.map_comp, Category.assoc, r, reassoc_of% l]

theorem TransportsAction.trans
    [(F ≫ G).obj.toFunctor.LeftLinear A]
    (l : TransportsAction F x a b u w) (r : TransportsAction G x c d w z)
    (he : μₗ (F ≫ G).obj.toFunctor x m = μₗ G.obj.toFunctor x (F.obj.toFunctor.obj m) ≫
      G.obj.toFunctor.map (μₗ F.obj.toFunctor x m)) :
    TransportsAction (F ≫ G) x (compPoint F G a c) (compPoint F G b d) u z := by
  unfold TransportsAction at *
  rw [he]
  change (_ ≫ G.obj.toFunctor.map _) ≫ G.obj.toFunctor.map (F.obj.toFunctor.map u) ≫
      G.obj.toFunctor.map b.hom ≫ d.hom =
    x ⊴ₗ (G.obj.toFunctor.map a.hom ≫ c.hom) ≫ z
  rw [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc (μₗ F.obj.toFunctor x m), l, Functor.map_comp, Category.assoc,
    ← μₗ_naturality_right_assoc, r, MonoidalLeftAction.actionHomRight_comp, Category.assoc]

theorem TransportsAction.compare {H : M ⟶ N} [H.obj.toFunctor.LeftLinear A]
    {s : H.obj.toFunctor.obj m ≅ n} {t : H.obj.toFunctor.obj m' ≅ n'}
    (l : TransportsAction F x a b u w) (r : TransportsAction H x s t u w) :
    μₗ F.obj.toFunctor x m ≫ F.obj.toFunctor.map u ≫ (b ≪≫ t.symm).hom =
      x ⊴ₗ (a ≪≫ s.symm).hom ≫ μₗ H.obj.toFunctor x m ≫ H.obj.toFunctor.map u := by
  unfold TransportsAction at *
  apply (cancel_mono t.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, r,
    MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_inv_hom_assoc, l]

end

end CatLib.FiniteSemisimpleBimoduleCategory
