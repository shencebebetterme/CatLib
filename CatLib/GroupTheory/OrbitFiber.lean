/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:16:37 +08:00
-/
module

public import CatLib.GroupTheory.OrbitProjection
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! # Fibers of equivariant maps and their quotients

Let a group act on `X` and `U`, with orbit projections to `Y` and `V`.
An equivariant map `X → U` induces a map `Y → V`. Over `u : U`, forgetting
the marking identifies exactly the orbits of the stabilizer of `u`,
even when both fibers are empty.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsOrbitProjection
open MulAction

/-- A map of orbit projections. The lower map can be given independently,
so its fibers have the original target types. -/
structure Square (G : Type*) [Group G] {X Y U V : Type*} [MulAction G X] [MulAction G U]
    (f : X → Y) (q : U → V) where
  source : IsOrbitProjection G f
  target : IsOrbitProjection G q
  upper : X → U
  lower : Y → V
  equivariant : ∀ g : G, ∀ x, upper (g • x) = g • upper x
  commutes : ∀ x, lower (f x) = q (upper x)

namespace Square
variable {G : Type*} [Group G] {X Y U V : Type*} [MulAction G X] [MulAction G U]
  {f : X → Y} {q : U → V} (S : Square G f q)

/-- Compose two equivariant maps and their induced maps of quotients. -/
def comp {A B : Type*} [MulAction G A] {r : A → B} (T : Square G r f) : Square G r q where
  source := T.source
  target := S.target
  upper := S.upper ∘ T.upper
  lower := S.lower ∘ T.lower
  equivariant g x := by simp only [Function.comp_apply,T.equivariant,S.equivariant]
  commutes x := by simp only [Function.comp_apply,T.commutes,S.commutes]

/-- The stabilizer of the base point acts on its fiber. -/
def fiber (u : U) : SubMulAction (stabilizer G u) X where
  carrier := {x | S.upper x = u}
  smul_mem' g x hx := by
    change S.upper (g.val • x) = u
    rw [S.equivariant,show S.upper x = u from hx]
    exact g.property

variable (u : U)

/-- Restrict the source projection to the fiber over `u`. -/
def onFiber (x : S.fiber u) : {y // S.lower y = q u} :=
  ⟨f x.val,(S.commutes x.val).trans (congrArg q x.property)⟩

/-- Forgetting the marking on a fixed fiber gives precisely the orbits
of the permutations fixing its base point. -/
theorem fiberProjection : IsOrbitProjection (stabilizer G u) (S.onFiber u) where
  surjective := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := S.source.surjective y
    have e := (S.commutes x).symm.trans hy
    obtain ⟨g,hg⟩ := (S.target.eq_iff _ _).mp e
    exact ⟨⟨g • x,(S.equivariant g x).trans hg⟩,Subtype.ext (S.source.map_smul g x)⟩
  eq_iff x y := by
    constructor
    · intro e
      obtain ⟨g,hg⟩ := (S.source.eq_iff x.val y.val).mp (congrArg Subtype.val e)
      have fix : g • u = u := calc
        g • u = g • S.upper x.val := congrArg (g • ·) (Eq.symm x.property)
        _ = S.upper (g • x.val) := (S.equivariant g _).symm
        _ = u := (congrArg S.upper hg).trans y.property
      exact ⟨⟨g,fix⟩,Subtype.ext hg⟩
    · rintro ⟨g,rfl⟩
      exact Subtype.ext (S.source.map_smul g.val x.val).symm

theorem nonempty_fiber_iff : Nonempty (S.fiber u) ↔ ∃ y, S.lower y = q u := by
  constructor
  · rintro ⟨x⟩
    exact ⟨_,(S.onFiber u x).property⟩
  · rintro ⟨y,e⟩
    obtain ⟨x,_⟩ := (S.fiberProjection u).surjective ⟨y,e⟩
    exact ⟨x⟩

/-- The stabilizer upstairs is the subgroup fixing the point within
the stabilizer of its image. -/
theorem stabilizer_fiber (x : S.fiber u) :
    stabilizer (stabilizer G u) x = (stabilizer G x.val).subgroupOf (stabilizer G u) := by
  ext g
  exact Subtype.ext_iff

/-- The relative index counts points in the fixed fiber lying over one
point of the quotient fiber. -/
theorem card_onFiber (x : S.fiber u) :
    Nat.card {a // S.onFiber u a = S.onFiber u x} =
      (stabilizer G x.val).relIndex (stabilizer G u) := by
  rw [(S.fiberProjection u).card_fiber_eq_index,S.stabilizer_fiber]
  rfl

/-- Fix both the point in the orbit quotient and the image in the other
marked space. The possible lifts form a homogeneous space. -/
def jointFiberEquivCosets (x : X) :
    {a // S.upper a = S.upper x ∧ f a = f x} ≃
      (stabilizer G (S.upper x)) ⧸
        (stabilizer G x).subgroupOf (stabilizer G (S.upper x)) := by
  let b : S.fiber (S.upper x) := ⟨x,rfl⟩
  rw [← show stabilizer (stabilizer G (S.upper x)) b =
    (stabilizer G x).subgroupOf (stabilizer G (S.upper x)) from S.stabilizer_fiber _ b]
  refine Equiv.trans ?_ ((S.fiberProjection _).fiberEquivCosets b)
  exact {
    toFun a := ⟨⟨a.val,a.property.1⟩,Subtype.ext a.property.2⟩
    invFun a := ⟨a.val.val,a.val.property,congrArg Subtype.val a.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

theorem card_jointFiber (x : X) :
    Nat.card {a // S.upper a = S.upper x ∧ f a = f x} =
      (stabilizer G x).relIndex (stabilizer G (S.upper x)) :=
  (Nat.card_congr (S.jointFiberEquivCosets x)).trans (Subgroup.index_eq_card _).symm

/-- No further classes are identified exactly when every symmetry of the
base point fixes each of its lifts. -/
theorem bijective_onFiber_iff :
    Function.Bijective (S.onFiber u) ↔
      ∀ x : S.fiber u, stabilizer G u ≤ stabilizer G x.val := by
  rw [Function.Bijective,(S.fiberProjection u).injective_iff,
    and_iff_left (S.fiberProjection u).surjective]
  constructor
  · exact fun h x g hg => congrArg Subtype.val (h x ⟨g,hg⟩)
  · exact fun h x g => Subtype.ext (h x g.property)

end Square
end CatLib.IsOrbitProjection
