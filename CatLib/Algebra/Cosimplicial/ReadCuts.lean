/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:19:23 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.LeftZero

/-! # Reading the three interior cuts of a word

The test algebra map sends each basis element to the basis element of its
triple of interior letters. Only this projection is needed to detect failure
of the cocycle equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Obstruction
open Words MonoidAlgebra
open L

/-- A cut between two successive vertices of `[3]`. -/
def cut (k : Fin 3) : Cut ⦋3⦌ where
  toFun i := if i ≤ k.castSucc then 0 else 1
  monotone' := by
    intro i j h
    dsimp
    split <;> split <;> omega

/-- Read the three interior letters. -/
def read : labels L ⦋3⦌ →* L × L × L where
  toFun x := (x.val (cut 0), x.val (cut 1), x.val (cut 2))
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Target := MonoidAlgebra ℤ (L × L × L)

/-- The algebra projection. -/
def project : MonoidAlgebra ℤ (labels L ⦋3⦌) →ₐ[ℤ] Target :=
  mapDomainAlgHom ℤ ℤ read

/-- The image of a basis letter under two successive cofaces. -/
def triple (i : Fin 4) (j : Fin 3) (x : L) : L × L × L :=
  read (expand (δ i) (expand (δ j) (letter x)))

/-- The corresponding image of the nilpotent difference. -/
def part (i : Fin 4) (j : Fin 3) : Target :=
  single (triple i j a) 1 - single (triple i j b) 1

theorem project_single (x : labels L ⦋3⦌) (r : ℤ) :
    project (single x r) = single (read x) r := mapDomain_single

/-- Read one coface of the proposed coboundary. -/
def image (i : Fin 4) : Target :=
  (1 - part i 1) * ((1 + part i 0) * (1 + part i 2))

/-- A first coface in word coordinates. -/
def first (j : Fin 3) :
    MonoidAlgebra ℤ (labels L ⦋1⦌) →ₐ[ℤ] MonoidAlgebra ℤ (labels L ⦋2⦌) :=
  mapDomainAlgHom ℤ ℤ (expand (δ j))

/-- Project after a second coface. -/
def second (i : Fin 4) : MonoidAlgebra ℤ (labels L ⦋2⦌) →ₐ[ℤ] Target :=
  project.comp (mapDomainAlgHom ℤ ℤ (expand (δ i)))

theorem project_difference (i : Fin 4) (j : Fin 3) :
    second i (first j difference) = part i j := by
  simp only [difference, map_sub]
  simp only [first, second, AlgHom.comp_apply, mapDomainAlgHom_apply,
    mapDomain_single, project_single, part, triple]

theorem project_moved (i : Fin 4) :
    project ((A.δ i moved : (MonoidAlgebra ℤ (labels L ⦋3⦌))ˣ).val) = image i := by
  change second i (first 1 (1 - difference) *
    (first 0 (1 + difference) * first 2 (1 + difference))) = _
  simp only [image, map_mul, map_add, map_sub, map_one, project_difference]

end Obstruction

end CatLib.Cosimplicial
