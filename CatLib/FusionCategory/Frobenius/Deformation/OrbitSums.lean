/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:38:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Coefficients

/-! # Independent copies of simple systems in a coefficient space
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

namespace Orbit
variable (B : ℕ → Representation K G V) {n : ℕ}

/-- The map sending a vector to its orbit function. -/
def column (ρ : Representation K G V) : V →ₗ[K] (G → V) :=
  LinearMap.pi fun g => ρ g

def rows (n : ℕ) : (Fin n → V) →ₗ[K] (G → V) :=
  ∑ i : Fin n, column (B i.val) ∘ₗ LinearMap.proj i

theorem rows_apply (v : Fin n → V) (g : G) :
    rows B n v g = ∑ i, B i.val g (v i) := by
  simp only [rows,LinearMap.sum_apply,Finset.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rfl

theorem rows_add (x : Fin (n+1) → V) :
    rows B (n+1) x = rows B n (x ∘ Fin.castSucc) + column (B n) (x (Fin.last n)) := by
  ext g
  rw [Pi.add_apply,rows_apply,rows_apply,Fin.sum_univ_castSucc]
  rfl

theorem shift (v : Fin n → V) (g h : G) :
    rows B n (fun i => B i.val g (v i)) h = rows B n v (h*g) := by
  simp only [rows_apply,map_mul,End.mul_apply]

def intersection (n : ℕ) : Subrepresentation (B n) where
  toSubmodule := (rows B n).range.comap (column (B n))
  apply_mem_toSubmodule := by
    rintro g v ⟨x,a⟩
    refine ⟨fun i => B i.val g (x i),funext fun h => ?_⟩
    rw [shift,a]
    change B n (h*g) v = B n h (B n g v)
    rw [map_mul,End.mul_apply]

theorem kernel_step (i : Injective (rows B n)) (h : ¬ Injective (rows B (n+1))) :
    intersection B n ≠ ⊥ := by
  intro u
  apply h
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
  rw [rows_add] at hx
  have last : x (Fin.last n) = 0 := by
    have m : x (Fin.last n) ∈ intersection B n :=
      ⟨-(x ∘ Fin.castSucc),by rw [map_neg]; exact (neg_eq_of_add_eq_zero_right hx)⟩
    rw [u] at m
    exact m
  rw [last,map_zero,add_zero] at hx
  have v := i (hx.trans (map_zero _).symm)
  exact funext fun j => Fin.lastCases last (fun a => congrFun v a) j

/-- At the first dependent family the last orbit factors through the earlier ones. -/
theorem factor (s : (B n).IsIrreducible) (i : Injective (rows B n))
    (h : ¬ Injective (rows B (n+1))) :
    ∃ T : V →ₗ[K] (Fin n → V), ∀ x, rows B n (T x) = column (B n) x := by
  have e := (IsSimpleOrder.eq_bot_or_eq_top (intersection B n)).resolve_left (kernel_step B i h)
  have m (x : V) : column (B n) x ∈ (rows B n).range :=
    show x ∈ intersection B n from by rw [e]; exact Submodule.mem_top
  let a := (column (B n)).codRestrict (rows B n).range m
  obtain ⟨t,b⟩ := (rows B n).rangeRestrict.exists_rightInverse_of_surjective
    (rows B n).range_rangeRestrict
  exact ⟨t.comp a,fun x => congrArg Subtype.val (LinearMap.congr_fun b (a x))⟩

theorem nontrivial_space (s : ρ.IsIrreducible) : Nontrivial V := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  exact bot_ne_top (α := Subrepresentation ρ) (Subrepresentation.ext (Subsingleton.elim _ _))

theorem repetition [FiniteDimensional K V] (s : (B n).IsIrreducible)
    (i : Injective (rows B n)) (h : ¬ Injective (rows B (n+1))) :
    ∃ j : Fin n, ∃ U : End K V, IsUnit U ∧ ∀ g, U * B n g = B j.val g * U := by
  obtain ⟨T,m⟩ := factor B s i h
  have a (g : G) (x : V) : T (B n g x) = fun j => B j.val g (T x j) := by
    apply i
    ext y
    rw [shift,m,m]
    change B n y (B n g x) = B n (y*g) x
    rw [map_mul,End.mul_apply]
  have := nontrivial_space s
  obtain ⟨x,k⟩ := exists_ne (0 : V)
  obtain ⟨j,v⟩ : ∃ j, T x j ≠ 0 := by
    by_contra! b
    have e := m x
    rw [show T x = 0 from funext b,map_zero] at e
    have z : B n 1 x = 0 := congrFun e.symm 1
    exact k (by rwa [map_one,End.one_apply] at z)
  let u : (B n).IntertwiningMap (B j.val) :=
    ⟨(LinearMap.proj j).comp T,fun g => LinearMap.ext fun y => congrFun (a g y) j⟩
  have l : Injective u.toLinearMap :=
    (Representation.IsIrreducible.injective_or_eq_zero u).resolve_right
      (fun e => v (DFunLike.congr_fun e x))
  exact ⟨j,u.toLinearMap,(End.isUnit_iff _).mpr ⟨l,LinearMap.injective_iff_surjective.mp l⟩,
    u.isIntertwining'⟩

end Orbit

end CatLib.Frobenius.Deformation
