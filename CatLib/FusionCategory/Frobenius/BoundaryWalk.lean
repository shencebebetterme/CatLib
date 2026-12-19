/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:06:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicalPullback

/-! # Paths assembled from the components of a normalization -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z w : X}

open Path.Homotopic
variable {G : Type} [Group G]
local notation "Q" => Path.Homotopic.Quotient

open groupCohomology Boundary
variable (T : Transport X G) (A : Rep.{0} ℂ G)

variable {J : Type} {Z : J → Type} [∀ j, TopologicalSpace (Z j)] (f : ∀ j, C(Z j,X))

/-- A path class may change components at a point with distinct lifts.
No choice of a lift of the whole path is needed. -/
inductive Walk : ∀ {x y : X}, Q x y → Prop
  | edge (j : J) {a b : Z j} (p : Path a b) :
      Walk (Path.Homotopic.Quotient.mk (p.map (f j).continuous))
  | refl (x : X) : Walk (Path.Homotopic.Quotient.refl x)
  | reverse {x y : X} {p : Q x y} : Walk p → Walk p.symm
  | join {x y z : X} {p : Q x y} {q : Q y z} : Walk p → Walk q → Walk (p.trans q)

theorem Transport.label_symm (p : Q x y) : T.label p.symm = (T.label p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← T.trans,Path.Homotopic.Quotient.trans_symm,T.refl]

def walkGroup (o : X) : Subgroup G where
  carrier := {g | ∃ p : Q o o, Walk f p ∧ T.label p = g}
  one_mem' := ⟨_,.refl o,T.refl o⟩
  mul_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨_,.join hq hp,T.trans q p⟩
  inv_mem' := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,.reverse hp,T.label_symm p⟩

theorem period_walk (c : cycles T A) (vanish : ∀ j, precompose T A (f j) c = 0)
    {p : Q x y} (h : Walk f p) : period c p = 0 := by
  induction h with
  | edge j p => exact congrArg (fun u => u.val _ _ p) (vanish j)
  | refl x => exact cycle_refl c x
  | @reverse x y p _ ih =>
    have e := period_trans c p p.symm
    rw [Path.Homotopic.Quotient.trans_symm,ih,map_zero,zero_add] at e
    exact e.symm.trans (cycle_refl c x)
  | join _ _ hp hq => rw [period_trans,hp,hq,map_zero,add_zero]

/-- A choice of representatives compatible with restriction. No linearity,
metric or uniqueness is required. -/
structure Representatives where
  choose : CubicalH1 T A → cycles T A
  section_eq : ∀ a, classOf T A (choose a) = a
  localRep : ∀ j, CubicalH1 (T.pull (f j)) A → cycles (T.pull (f j)) A
  zero : ∀ j, localRep j 0 = 0
  natural : ∀ j a, precompose T A (f j) (choose a) =
    localRep j (pullback T A (f j) a)

theorem Representatives.period_eq_zero (s : Representatives T A f) (a : CubicalH1 T A)
    (ha : ∀ j, pullback T A (f j) a = 0) {p : Q x y} (h : Walk f p) :
    period (s.choose a) p = 0 :=
  period_walk T A f _ (fun j => by rw [s.natural,ha,s.zero]) h

end CatLib.Frobenius.PathGeometry
