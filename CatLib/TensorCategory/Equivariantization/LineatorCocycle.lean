/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:19:09 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.LineatorDefect
public import CatLib.TensorCategory.Equivariantization.Coherence

/-! # Associativity of lineator defects

Pasting the four multiplication squares around a triple of group elements
gives the twisted two-cocycle identity for their scalar discrepancies.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction.Lineator
open CategoryTheory MonoidalCategory Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    {F : C ⥤ D} (u : ∀ g : G, F ⋙ act D g ≅ act C g ⋙ F)

theorem transport {i j : G} (p : i = j) (X : C) :
    (u i).hom.app X ≫ F.map (eqToHom (congrArg (fun t => (act C t).obj X) p)) =
      eqToHom (congrArg (fun t => (act D t).obj (F.obj X)) p) ≫ (u j).hom.app X := by
  subst j
  simp

variable (g h t : G) (X : C)

private theorem direct_assoc :
    (mulIso D g h).hom.app ((act D t).obj (F.obj X)) ≫ (direct u (g*h) t).hom.app X ≫
      F.map (eqToHom (congrArg (fun i => (act C i).obj X) (mul_assoc g h t))) =
    (act D g).map ((mulIso D h t).hom.app (F.obj X)) ≫ (direct u g (h*t)).hom.app X := by
  rw [direct_app,direct_app,Category.assoc,transport u (mul_assoc g h t) X,mulIso_assoc_assoc]

private theorem successive_assoc :
    (act D g).map ((act D h).map ((u t).hom.app X)) ≫
      (successive u g h).hom.app ((act C t).obj X) ≫ F.map ((mulIso C (g*h) t).hom.app X) ≫
        F.map (eqToHom (congrArg (fun i => (act C i).obj X) (mul_assoc g h t))) =
    (act D g).map ((successive u h t).hom.app X) ≫ (u g).hom.app ((act C (h*t)).obj X) ≫
      F.map ((mulIso C g (h*t)).hom.app X) := by
  have n := (u g).hom.naturality ((mulIso C h t).hom.app X)
  simp only [Functor.comp_map] at n
  simp only [successive_app,Functor.map_comp,Category.assoc]
  rw [reassoc_of% n,← F.map_comp ((act C g).map ((mulIso C h t).hom.app X)),mulIso_assoc,Functor.map_comp,Functor.map_comp]

private theorem step :
    (act D g).map ((act D h).map ((u t).hom.app X)) ≫
      (direct u g h).hom.app ((act C t).obj X) ≫ F.map ((mulIso C (g*h) t).hom.app X) =
    (mulIso D g h).hom.app ((act D t).obj (F.obj X)) ≫ (successive u (g*h) t).hom.app X := by
  have n := (mulIso D g h).hom.naturality ((u t).hom.app X)
  simp only [Functor.comp_map] at n
  rw [direct_app,successive_app,Category.assoc,reassoc_of% n]

theorem cocycle {k : Type*} [Field k] [Preadditive D] [Linear k D] [(act D g).Linear k]
    {a b c d : kˣ}
    (p : (successive u g h).hom.app ((act C t).obj X) =
      (a : k) • (direct u g h).hom.app ((act C t).obj X))
    (q : (successive u (g*h) t).hom.app X = (b : k) • (direct u (g*h) t).hom.app X)
    (r : (successive u h t).hom.app X = (c : k) • (direct u h t).hom.app X)
    (s : (successive u g (h*t)).hom.app X = (d : k) • (direct u g (h*t)).hom.app X)
    (nz : 𝟙 (F.obj ((act C (g*(h*t))).obj X)) ≠ 0) : a*b = c*d := by
  let w := (act D g).map ((mulIso D h t).hom.app (F.obj X)) ≫ (direct u g (h*t)).hom.app X
  have nw : w ≠ 0 := fun z => nz (by simpa only [z,Limits.comp_zero,Functor.comp_obj] using (IsIso.inv_hom_id w).symm)
  have m := successive_assoc u g h t X
  rw [p,r,Linear.smul_comp,Linear.comp_smul,reassoc_of% (step u g h t X),q,Linear.smul_comp,Linear.comp_smul,
    direct_assoc,Functor.map_smul,Linear.smul_comp,direct_app u h t,Functor.map_comp,Category.assoc,
    ← successive_app,s,Linear.comp_smul,smul_smul,smul_smul] at m
  apply Units.ext
  exact smul_left_injective k nw m

end CatLib.CategoricalGroupAction.Lineator
