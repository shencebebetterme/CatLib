/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:28:43 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.LiftOperations

/-! # Bilinearity of the relative Yoneda product
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]
  (hP : P.Resolves U) (hQ : Q.Resolves U)
  {Y : C} {m n : ℕ}

/-- Bilinear composition on the cohomology modules of the two resolutions. -/
def yonedaLinear (Y : C) (m n : ℕ) :
    (P.complex k (Q.obj 0)).homology m →ₗ[k] (Q.complex k Y).homology n →ₗ[k]
      (P.complex k Y).homology (m+n) where
  toFun x :=
    { toFun := yoneda k hP hQ x
      map_add' := by
        intro y z
        obtain ⟨g, rfl⟩ := P.classOf_surjective k _ m x
        obtain ⟨f, rfl⟩ := Q.classOf_surjective k _ n y
        obtain ⟨f', rfl⟩ := Q.classOf_surjective k _ n z
        let l := hP.lifting hQ m g.val g.property
        rw [← map_add, yoneda_classOf k hP hQ g _ l, yoneda_classOf k hP hQ g f l,
          yoneda_classOf k hP hQ g f' l, Lifting.product_add, map_add]
      map_smul' := by
        intro a y
        obtain ⟨g, rfl⟩ := P.classOf_surjective k _ m x
        obtain ⟨f, rfl⟩ := Q.classOf_surjective k _ n y
        let l := hP.lifting hQ m g.val g.property
        rw [RingHom.id_apply, ← map_smul, yoneda_classOf k hP hQ g _ l,
          yoneda_classOf k hP hQ g f l, Lifting.product_smul, map_smul] }
  map_add' x x' := by
    apply LinearMap.ext
    intro y
    change yoneda k hP hQ (x+x') y = yoneda k hP hQ x y + yoneda k hP hQ x' y
    obtain ⟨g, rfl⟩ := P.classOf_surjective k _ m x
    obtain ⟨g', rfl⟩ := P.classOf_surjective k _ m x'
    obtain ⟨f, rfl⟩ := Q.classOf_surjective k _ n y
    let l := hP.lifting hQ m g.val g.property
    let l' := hP.lifting hQ m g'.val g'.property
    rw [← map_add, yoneda_classOf k hP hQ (g+g') f (l.add l'), yoneda_classOf k hP hQ g f l,
      yoneda_classOf k hP hQ g' f l', Lifting.add_product, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change yoneda k hP hQ (a • x) y = a • yoneda k hP hQ x y
    obtain ⟨g, rfl⟩ := P.classOf_surjective k _ m x
    obtain ⟨f, rfl⟩ := Q.classOf_surjective k _ n y
    let l := hP.lifting hQ m g.val g.property
    rw [← map_smul, yoneda_classOf k hP hQ (a • g) f (l.smul k a),
      yoneda_classOf k hP hQ g f l, Lifting.smul_product, map_smul]

theorem yonedaLinear_apply (x : (P.complex k (Q.obj 0)).homology m)
    (y : (Q.complex k Y).homology n) :
    yonedaLinear k hP hQ Y m n x y = yoneda k hP hQ x y := rfl

end CatLib.Augmented
