/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:55:45 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Frame

/-! # The basic bimodule of a tracial inclusion -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

namespace Inclusion

abbrev res := ModuleCat.restrictScalars.{0} P.ι.toRingHom
abbrev coind := ModuleCat.coextendScalars.{0,0,0} P.ι.toRingHom
abbrev base := P.res.obj (regular M)
abbrev action := P.coind ⋙ P.res

variable {X Y : ModuleCat.{0} N}

def entries (f : P.coind.obj X) : P.base →ₗ[N] X := f

@[ext] theorem coind_ext {f g : P.coind.obj X} (h : ∀ x : M, P.entries f x = P.entries g x) :
    f = g := LinearMap.ext h

theorem entries_mul (f : P.coind.obj X) (b x : M) :
    P.entries (b • f) x = P.entries f (x * b) := rfl

theorem entries_left (f : P.coind.obj X) (a : N) (x : M) :
    P.entries f (P.ι a * x) = a • P.entries f x := (P.entries f).map_smul a x

/-- The expectation pairing, currying one factor. -/
def pair (y : M) : P.base ⟶ regular N :=
  ModuleCat.ofHom (X:=P.base) (Y:=N) {
    toFun := fun x : M => P.E (x * y)
    map_add' := fun x z : M => by rw [add_mul,map_add]
    map_smul' := fun a (x : M) => by
      change P.E (P.ι a * x * y) = a * P.E (x * y)
      rw [mul_assoc,P.left] }

def rightMul (a : N) : P.base ⟶ P.base :=
  ModuleCat.ofHom (X:=P.base) (Y:=P.base) {
    toFun := fun x : M => x * P.ι a
    map_add' := fun x z : M => add_mul x z (P.ι a)
    map_smul' := fun b (x : M) => mul_assoc (P.ι b) x (P.ι a) }

end Inclusion

namespace Basis
variable {P} (B : Basis P)

def frame : Frame P.base where
  size := B.size
  p i := P.pair (star (B.b i))
  q i := ModuleEilenbergWatts.element (X:=P.base) (B.b i)
  total := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_sum,LinearMap.sum_apply]
    exact B.expand x

theorem gram (i j : Fin B.size) : (B.frame.q i ≫ B.frame.p j).hom 1 =
    P.E (B.b i * star (B.b j)) := by
  change P.E (P.ι 1 * B.b i * star (B.b j)) = _
  rw [map_one,one_mul]

theorem orthogonal : B.frame.Orthogonal := by
  intro i j
  rw [gram,gram,← P.adjoint,star_mul,star_star]

theorem dim : Frame.dim P B.frame = B.index := by
  simp only [Frame.dim,Frame.trace,Frame.value,Category.id_comp,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => (P.tr a).re) (B.gram i i)

theorem positive : 0 < B.index := by
  rw [← B.dim]
  apply Frame.Orthogonal.positive _ _ B.orthogonal
  intro h
  have e := congrArg (fun f : P.base ⟶ P.base => P.tr (P.E (f.hom (1 : M)))) h
  change P.tr (P.E 1) = P.tr (P.E 0) at e
  simp [P.expect_one,P.normalized] at e

theorem trace (a : N) :
    Frame.trace P B.frame (P.rightMul a) = (B.index : ℂ) * P.tr a := by
  rw [← B.trace_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P.tr (P.E (P.ι 1 * B.b i * P.ι a * star (B.b i))) = _
  rw [map_one,one_mul]

end Basis

end CatLib.Subfactor
