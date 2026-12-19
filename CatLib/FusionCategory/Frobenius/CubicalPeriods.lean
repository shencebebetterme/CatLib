/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:01:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PathCoordinates
public import CatLib.FusionCategory.Frobenius.FiniteRestriction

/-! # Degree-one cubical cohomology with local coefficients

In a trivialization of the fibres, T records parallel transport. A
one-cochain takes values at the final endpoint of each edge. Its two
integrals across every singular square agree after transport.
-/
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

abbrev Edges (X : Type) [TopologicalSpace X] (A : Rep.{0} ℂ G) :=
  ∀ x y : X, Path x y → A

def Closed (c : Edges X A) : Prop :=
  (∀ x, c x x (Path.refl x) = 0) ∧
  ∀ {x y z w : X} (p : Path x y) (q : Path y z) (u : Path x w) (v : Path w z),
    Fills p q u v →
    A.ρ (T.along q) (c x y p) + c y z q = A.ρ (T.along v) (c x w u) + c w z v

def cycles : Submodule ℂ (Edges X A) where
  carrier := {c | Closed T A c}
  zero_mem' := by
    refine ⟨fun _ => rfl,?_⟩
    intro x y z w p q u v _; simp
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x => by simp [ha.1,hb.1],?_⟩
    intro x y z w p q u v h
    simp only [Pi.add_apply,map_add]
    rw [add_add_add_comm,ha.2 p q u v h,hb.2 p q u v h,add_add_add_comm]
  smul_mem' := by
    intro k a ha
    refine ⟨fun x => by simp [ha.1],?_⟩
    intro x y z w p q u v h
    simp only [Pi.smul_apply,map_smul,← smul_add]
    rw [ha.2 p q u v h]

def coboundary : (X → A) →ₗ[ℂ] cycles T A where
  toFun f := ⟨fun x y p => A.ρ (T.along p) (f x) - f y,by
    refine ⟨fun x => by simp,?_⟩
    intro x y z w p q u v h
    have e := T.along_homotopic h.homotopic
    rw [Transport.along_trans,Transport.along_trans] at e
    simp only [map_sub,← Module.End.mul_apply,← map_mul,e]
    abel⟩
  map_add' f g := by
    apply Subtype.ext
    funext x y p
    simp [map_add]
    abel
  map_smul' k f := by
    apply Subtype.ext
    funext x y p
    simp [smul_sub]

abbrev CubicalH1 := (cycles T A) ⧸ LinearMap.range (coboundary T A)

variable {T A} (c : cycles T A)

theorem cycle_refl (x : X) : c.val x x (Path.refl x) = 0 := by
  exact c.property.1 x

theorem cycle_trans (p : Path x y) (q : Path y z) :
    c.val x z (p.trans q) = A.ρ (T.along q) (c.val x y p) + c.val y z q := by
  simpa only [cycle_refl,map_zero,zero_add] using
    (c.property.2 p q _ _ (fills_trans p q)).symm

theorem cycle_homotopic {p q : Path x y} (h : p.Homotopic q) :
    c.val x y p = c.val x y q := by
  simpa only [cycle_refl,Transport.along_refl,map_one,Module.End.one_apply,
    add_zero,map_zero,zero_add] using c.property.2 _ _ _ _ (fills_homotopic h)

def period (p : Q x y) : A :=
  Quotient.lift (c.val x y) (fun _ _ h => cycle_homotopic c h) p

theorem period_trans (p : Q x y) (q : Q y z) :
    period c (p.trans q) = A.ρ (T.label q) (period c p) + period c q := by
  induction p with | mk p =>
  induction q with | mk q =>
  exact cycle_trans c p q

end CatLib.Frobenius.PathGeometry
