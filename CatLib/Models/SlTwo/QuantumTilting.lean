/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:00:31 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumAlcove
public import CatLib.HopfAlgebra.Quantum.SL2.Tilting

/-! # Weyl modules as summands of tensor powers

For each string through the first affine wall, successive upper
Clebsch–Gordan inclusions realize its full divided-power action as a
summand. The lower and upper channels together resolve all tilting
objects modulo strongly negligible maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open CategoryTheory MonoidalCategory Generators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2))

/-- The upper channel is defined through (and including) the wall. -/
def presentation : ∀ n : ℕ, n ≤ ℓ+1 → Envelope (fundamental q) (moduleData q n)
  | 0, _ => by
    rw [moduleData_zero]
    exact (Tilting.unit q).presentation
  | 1, _ => by
    rw [moduleData_one q (not_self_inverse h)]
    exact (Tilting.standard q).presentation
  | n+2, hn => by
    have l := qint_ne_zero h hn
    have b := not_self_inverse h
    exact ((presentation (n+1) (by omega)).append true).retract
      (upProj_divided q n b l) (up_divided q n b l) (orthogonality q n (denominator q n l)).1

/-- The actual tilting module, before passage to the quotient. -/
def tilting (n : ℕ) (hn : n ≤ ℓ+1) : Tilting q where
  I := Fin (n+1)
  act := moduleData q n
  presentation := presentation h n hn

def changePresentation {I : Type} [Fintype I] [DecidableEq I] {A B : DividedOperators k I}
    (D : Envelope (fundamental q) A) (D' : Envelope (fundamental q) B) (e : A = B) :
    (⟨I,A,D⟩ : Tilting q) ≅ (⟨I,B,D'⟩ : Tilting q) := by
  subst B
  exact Summand.presentationIso A D D'

def zeroIso : tilting h 0 (by omega) ≅ 𝟙_ (Tilting q) :=
  changePresentation (presentation h 0 (by omega)) (Tilting.unit q).presentation
    (moduleData_zero q)

def oneIso : tilting h 1 (by omega) ≅ Tilting.standard q :=
  changePresentation (presentation h 1 (by omega)) (Tilting.standard q).presentation
    (moduleData_one q (not_self_inverse h))

include h

theorem resolve_standard : Resolution (alcove q ℓ) (std q) 1 := by
  rw [← moduleData_one q (not_self_inverse h)]
  exact resolved_or_wall h _ (by omega)

theorem resolve (X : Tilting q) : Resolution (alcove q ℓ) X.act 1 := by
  refine Tilting.resolve _ ?_ (resolve_standard h) ?_ X
  · rw [← moduleData_zero q]
    exact resolved 0 (by omega)
  · rintro ⟨_ | n, hn⟩
    · change Resolution _ (DividedOperators.tensor q (moduleData q 0) (std q)) _
      rw [moduleData_zero]
      let e := λ_ (Tilting.standard q)
      exact (resolve_standard h).retract e.inv.property e.hom.property
        (congrArg Subtype.val e.hom_inv_id)
    · exact resolve_succ h n (by omega)

end CatLib.QuantumSL2.Weyl
