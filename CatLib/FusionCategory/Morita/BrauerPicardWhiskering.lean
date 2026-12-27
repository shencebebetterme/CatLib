/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:10:26 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardScale

/-! # Whiskering and reassociation along a chain of edges -/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard.PreSimplex
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {ι : Type} [Preorder ι] (x : PreSimplex k C ι)
    {i j l m n o : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m} {s : m ≤ n} {t : n ≤ o}

abbrev Obj (p : i ≤ j) := (x.edge i j p).val.carrier

abbrev mul (a : x.Obj p) (b : x.Obj q) : x.Obj (p.trans q) :=
  (x.triangle p q).tensor.obj.toFunctor.obj (a,b)

abbrev map {a a' : x.Obj p} {b b' : x.Obj q} (f : a ⟶ a') (g : b ⟶ b') :
    x.mul a b ⟶ x.mul a' b' :=
  (x.triangle p q).tensor.obj.toFunctor.map (f ×ₘ g)

abbrev left (a : x.Obj p) {b b' : x.Obj q} (g : b ⟶ b') : x.mul a b ⟶ x.mul a b' :=
  x.map (𝟙 a) g

abbrev right {a a' : x.Obj p} (f : a ⟶ a') (b : x.Obj q) : x.mul a b ⟶ x.mul a' b :=
  x.map f (𝟙 b)
local infixr:70 " ⋆ " => x.mul
local infixr:81 " ◁ " => x.left
local infixl:81 " ▷ " => x.right

abbrev α (a : x.Obj p) (b : x.Obj q) (c : x.Obj r) :
    (a ⋆ b) ⋆ c ⟶ a ⋆ b ⋆ c :=
  (x.tetrahedron p q r).val.hom.app (a,b,c)

theorem nonzero {a : x.Obj p} {b : x.Obj q} (ha : ¬ IsZero a) (hb : ¬ IsZero b) :
    ¬ IsZero (a ⋆ b) :=
  (x.triangle p q).not_isZero (x.edge _ _ p).property (x.edge _ _ q).property
    (x.edge _ _ (p.trans q)).property ha hb

variable {a a' a'' : x.Obj p} {b b' b'' : x.Obj q} {c c' : x.Obj r}

theorem map_id (a : x.Obj p) (b : x.Obj q) : x.map (𝟙 a) (𝟙 b) = 𝟙 (a ⋆ b) :=
  (x.triangle p q).tensor.obj.toFunctor.map_id (a,b)

theorem map_comp (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    x.map f g ≫ x.map f' g' = x.map (f ≫ f') (g ≫ g') :=
  ((x.triangle p q).tensor.obj.toFunctor.map_comp (f ×ₘ g) (f' ×ₘ g')).symm

theorem right_comp (f : a ⟶ a') (g : a' ⟶ a'') (b : x.Obj q) :
    (f ≫ g) ▷ b = f ▷ b ≫ g ▷ b :=
  ((x.triangle p q).tensor.obj.first b).map_comp _ _

theorem left_comp (a : x.Obj p) (f : b ⟶ b') (g : b' ⟶ b'') :
    a ◁ (f ≫ g) = a ◁ f ≫ a ◁ g :=
  ((x.triangle p q).tensor.obj.second a).map_comp _ _

@[reassoc] theorem naturality (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    x.map (x.map f g) h ≫ x.α a' b' c' = x.α a b c ≫ x.map f (x.map g h) :=
  (x.tetrahedron p q r).val.hom.naturality (f ×ₘ g ×ₘ h)

@[reassoc] theorem naturality_first (f : a ⟶ a') (b : x.Obj q) (c : x.Obj r) :
    (f ▷ b) ▷ c ≫ x.α a' b c = x.α a b c ≫ f ▷ (b ⋆ c) := by
  have h := x.naturality f (𝟙 b) (𝟙 c)
  rw [x.map_id] at h
  exact h

@[reassoc] theorem naturality_middle (a : x.Obj p) (g : b ⟶ b') (c : x.Obj r) :
    (a ◁ g) ▷ c ≫ x.α a b' c = x.α a b c ≫ a ◁ (g ▷ c) :=
  x.naturality (𝟙 a) g (𝟙 c)

@[reassoc] theorem naturality_last (a : x.Obj p) (b : x.Obj q) (h : c ⟶ c') :
    (a ⋆ b) ◁ h ≫ x.α a b c' = x.α a b c ≫ a ◁ b ◁ h := by
  have e := x.naturality (𝟙 a) (𝟙 b) h
  rw [x.map_id] at e
  exact e

theorem map_smul_left (a : x.Obj p) (z : kˣ) (g : b ⟶ b') :
    a ◁ (z • g) = z • (a ◁ g) := by
  let := ((x.triangle p q).tensor.property.2 a).2
  exact ((x.triangle p q).tensor.obj.second a).map_units_smul z g

theorem map_smul_right (z : kˣ) (f : a ⟶ a') (b : x.Obj q) :
    (z • f) ▷ b = z • (f ▷ b) := by
  let := ((x.triangle p q).tensor.property.1 b).2
  exact ((x.triangle p q).tensor.obj.first b).map_units_smul z f

end CatLib.BrauerPicard.PreSimplex
