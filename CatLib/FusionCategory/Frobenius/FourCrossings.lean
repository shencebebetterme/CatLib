/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:47:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordAssociator

/-! # Four-strand crossings on a left-associated tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

attribute [local instance] finite_end

namespace Four
variable (X : C)

abbrev chain := ((X ⊗ X) ⊗ X) ⊗ X

def a : Aut (chain X) :=
  Aut.of (whiskerRightIso (whiskerRightIso (β_ X X) X) X)

def b : Aut (chain X) := Aut.of (whiskerRightIso (lastCrossing X X) X)

def c : Aut (chain X) := Aut.of (lastCrossing X (X ⊗ X))

theorem ab : a X * b X * a X = b X * a X * b X := by
  apply Aut.ext
  apply Iso.ext
  have h := congrArg (fun v => ((α_ X X X).hom ≫ v ≫ (α_ X X X).inv) ▷ X)
    (yang_baxter X X X)
  simp only [Aut.mul_asIso,Iso.trans_hom,a,b ,whiskerRightIso_hom,
    lastCrossing,whiskerLeftIso_hom,Iso.symm_hom]
  convert h using 1 <;> monoidal

theorem bc : b X * c X * b X = c X * b X * c X := by
  apply Aut.ext
  exact Iso.ext (lastCrossing_braid X X).symm

theorem ac : a X * c X = c X * a X := by
  apply Aut.ext
  exact Iso.ext (lastCrossing_natural X (β_ X X).hom).symm

def artin : GroupOn 4 →* Aut (chain X) :=
  lift (n := 4) ![a X,b X,c X] (by
    intro i j h
    fin_cases i <;> fin_cases j <;> try (exfalso; revert h; decide)
    exact ac X) (by
    intro i j h
    fin_cases i <;> fin_cases j <;> try (exfalso; revert h; decide)
    exacts [ab X,bc X])

abbrev pro := completion (GroupOn 4)
def u : pro := incl _ (generator 4 0)
def v : pro := incl _ (generator 4 1)
def w : pro := incl _ (generator 4 2)

theorem uv : u*v*u = v*u*v := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 4 r})
    (Relation.adjacent 0 1 rfl)
  simp only [u,v,← map_mul]
  simpa only [generator,PresentedGroup.of,map_mul] using congrArg (incl (GroupOn 4)) e

theorem vw : v*w*v = w*v*w := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 4 r})
    (Relation.adjacent 1 2 rfl)
  simpa only [v,w,generator,PresentedGroup.of,map_mul] using congrArg (incl (GroupOn 4)) e

theorem uw : u*w = w*u := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 4 r})
    (Relation.distant 0 2 (by decide))
  simpa only [u,w,generator,PresentedGroup.of,map_mul] using congrArg (incl (GroupOn 4)) e

structure Lift (κ : ℂ ≃+* PadicAlgCl ℓ) where
  op : pro →* End (chain X)
  cont : PlaceContinuous κ.toRingHom op
  left : op u = Aut.toEnd (a X)
  middle : op v = Aut.toEnd (b X)
  right : op w = Aut.toEnd (c X)

theorem simultaneous (h : Dominates X) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      Nonempty (System C κ) ∧ Nonempty (Lift X κ) := by
  have : Group.FG (GroupOn 4) := Group.fg_iff.mpr
    ⟨Set.range (generator 4),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  obtain ⟨ℓ,t,κ,d,e⟩ := bounded_two (letters X X X) (Aut.toEnd.comp (artin X))
  obtain ⟨T,k,r⟩ := extend_algebra _ e
  refine ⟨ℓ,t,κ,system_exists h d,⟨⟨T,k,?_,?_,?_⟩⟩⟩
  · rw [u,r,MonoidHom.comp_apply,artin,lift_generator]; rfl
  · rw [v,r,MonoidHom.comp_apply,artin,lift_generator]; rfl
  rw [w,r,MonoidHom.comp_apply,artin,lift_generator]; rfl

end Four

end Cable


end CatLib.Frobenius.Growth
