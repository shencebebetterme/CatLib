/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:48 +08:00
-/
module

public import CatLib.TwoCategory.Center.Comparison

/-! # Unpacking the two-sided action

The action formulation uses a comparison for successive arbitrary
pairs `u v : G × H`, without a choice of stabilizer or paths. We prove
it is equivalent to the translation coordinates used by the comparison.
In the regular module the two one-sided constraints and the mixed
interchange are obtained by restricting these pairs to the two axes.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {G H J K : Type*} [Group G] [Group H] [Group J] [AddCommGroup K]
  (r : H →* G)

/-- An equivariant endofunctor together with its normalized action
compositor. The four-point law is the module 2-functor coherence. -/
@[ext] structure ModuleEnd (K : Type*) [AddCommGroup K] where
  objMap : RegularMap r
  compositor : G → G × H → G × H → K
  unitLeft (x : G) (u : G × H) : compositor x 1 u = 0
  unitRight (x : G) (u : G × H) : compositor x u 1 = 0
  assoc (x : G) (u v w : G × H) :
    compositor x u v + compositor x (u * v) w =
      compositor (act r x u) v w + compositor x u (v * w)

/-- Read the module constraints directly on consecutive pairs. -/
def unpack (F : BimoduleEnd r K) : ModuleEnd r K where
  objMap := F.label
  compositor x u v := F.cell x (act r x u) (act r (act r x u) v) u.2 v.2
  unitLeft x u := by rw [act_one]; exact F.left _ _ _
  unitRight x u := by rw [act_one]; exact F.right _ _ _
  assoc x u v w := by
    rw [act_mul, act_mul]
    exact F.pentagon _ _ _ _ _ _ _

/-- Evaluate the module constraints on pairs with prescribed endpoints. -/
def pack (F : ModuleEnd r K) : BimoduleEnd r K where
  label := F.objMap
  cell i j k a b := F.compositor i (arrow r i j a) (arrow r j k b)
  left _ _ _ := by rw [arrow_id, F.unitLeft]
  right _ _ _ := by rw [arrow_id, F.unitRight]
  pentagon i j k l a b c := by
    simpa only [act_arrow, arrow_comp] using
      F.assoc i (arrow r i j a) (arrow r j k b) (arrow r k l c)

/-- Neither coordinate system drops any coherence data. -/
def moduleCoordinates : BimoduleEnd r K ≃ ModuleEnd r K where
  toFun := unpack r
  invFun := pack r
  left_inv F := by
    refine Twist.ext ?_ ?_
    · rfl
    funext i j k a b
    simp [pack, unpack, act_arrow]
    rfl
  right_inv F := by
    refine ModuleEnd.ext ?_ ?_
    · rfl
    funext x u v
    simp [pack, unpack]

/-- A transformation of two action presentations has comparison
components `t(x,u)` for arbitrary pairs, including both axes. -/
@[ext] structure ModuleMap (F D : ModuleEnd r K) where
  fixed : F.objMap = D.objMap
  cmp : G → G × H → K
  unit (x : G) : cmp x 1 = 0
  assoc (x : G) (u v : G × H) :
    F.compositor x u v + cmp x (u * v) =
      cmp x u + cmp (act r x u) v + D.compositor x u v

/-- The description also agrees on transformation data. -/
def mapCoordinates (F D : BimoduleEnd r K) :
    (F ⟶ D) ≃ ModuleMap r (unpack r F) (unpack r D) where
  toFun f := {
    fixed := f.point
    cmp := fun i u => f.cmp i (act r i u) u.2
    unit := fun i => by rw [act_one]; exact f.unit _
    assoc := fun i u v => by rw [act_mul]; exact f.square _ _ _ _ _ }
  invFun t := {
    point := t.fixed
    cmp := fun i j a => t.cmp i (arrow r i j a)
    unit := fun i => by rw [arrow_id, t.unit]
    square := fun i j k a b => by
      have h := t.assoc i (arrow r i j a) (arrow r j k b)
      simp only [unpack, act_arrow, arrow_comp] at h
      exact h }
  left_inv f := by
    apply Gauge.ext
    funext i j a
    simp only [act_arrow]
    rfl
  right_inv t := by
    apply ModuleMap.ext
    funext i u
    simp only [arrow_act]

/-- The axis-free equation on all pairs is exactly the modification equation. -/
theorem modification_iff {F D : BimoduleEnd r K} (f g : F ⟶ D) (m : G → K) :
    (∀ i j a, f.cmp i j a + m j = m i + g.cmp i j a) ↔
    ∀ i u, (mapCoordinates r F D f).cmp i u + m (act r i u) =
      m i + (mapCoordinates r F D g).cmp i u := by
  constructor
  · exact fun h i u => h i (act r i u) u.2
  · intro h i j a
    have t := h i (arrow r i j a)
    simp only [mapCoordinates, Equiv.coe_fn_mk, act_arrow] at t
    exact t

end CatLib.TwoCategory.HigherCenter
