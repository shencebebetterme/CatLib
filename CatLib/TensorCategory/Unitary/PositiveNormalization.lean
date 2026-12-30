/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:39:26 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Replacement
public import CatLib.TensorCategory.Unitary.Conjugate
public import CatLib.CategoryTheory.Dagger.Polar.Product

/-! # Positive normalization of a dagger functor

Polar decomposition turns a unitary model into a positive change of
the tensor constraints on the original dagger functor. This construction
uses no finiteness or semisimplicity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Functor.Monoidal CStarCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [DaggerCategory C] {F G H : C ⥤ D} [F.Monoidal]

section

variable [DaggerCategory D] [UnitaryMonoidalCategory D]

/-- A unitary comparison after a monoidal isomorphism preserves
unitarity for the structure transported along their composite. -/
theorem IsUnitary.transport_comp [G.Monoidal] (u : IsUnitary G)
    (i : F ≅ G) [i.hom.IsMonoidal] (j : G ≅ H) (h : ∀ X, IsUnitaryIso (j.app X)) :
    letI := Functor.Monoidal.transport (i ≪≫ j)
    IsUnitary H := by
  let := Functor.Monoidal.transport j
  let := natTransIsMonoidal_of_transport j
  let : (i ≪≫ j).hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ j.hom))
  rw [transport_eq (i ≪≫ j)]
  exact u.transport j h

end

variable [Preadditive D] [Linear ℂ D] [CStarCategory D] [UnitaryMonoidalCategory D]

/-- The underlying dagger functor need not change. One can choose a
positive natural automorphism to normalize both tensor constraints. -/
theorem isUnitarizable_iff_positive (h : PreservesDagger F) :
    IsUnitarizable F ↔ ∃ p : F ≅ F, NatPositive p.hom ∧
      (letI := Functor.Monoidal.transport p; IsUnitary F) := by
  constructor
  · intro H
    obtain ⟨G,m,i,c,u⟩ := isUnitarizable_iff.mp H
    obtain ⟨v,p,hv,hp,w⟩ := natural_polar u.map h i.symm
    refine ⟨i ≪≫ v,?_,u.transport_comp i v hv⟩
    have eq : i ≪≫ v = p.symm := by
      calc
        _ = (v ≪≫ p).symm ≪≫ v := by rw [w]; rfl
        _ = p.symm := by ext; simp
    rw [eq]
    exact (positive_iff _).mpr fun X =>
      Positive.inv (e := p.app X) ((positive_iff _).mp hp X)
  · rintro ⟨p,_,u⟩
    exact ⟨F,p,u⟩

open TensorCategory

/-- A tensor functor admits a unitary model exactly when one can obtain
one by a positive conjugation at its values. The conjugating family need
not be natural when the starting functor fails to preserve the dagger. -/
theorem isUnitarizable_iff_conjugate :
    IsUnitarizable F ↔ ∃ w : ∀ X, F.obj X ≅ F.obj X,
      (∀ X, Positive (w X).hom) ∧ IsUnitary (conjFunctor F w) := by
  constructor
  · intro h
    obtain ⟨G,m,i,c,u⟩ := isUnitarizable_iff.mp h
    let w := fun X => modulus (i.app X)
    let j := conjFunctorIso F w
    let k := i.symm ≪≫ j
    have a : k.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (i.inv ≫ j.hom))
    have h (X) : IsUnitaryIso (k.app X) := by
      have e : k.app X = (phase (i.app X)).symm := by
        apply Iso.ext
        change (i.app X).inv ≫ (modulus (i.app X)).hom = (phase (i.app X)).inv
        rw [← phase_cancel,Iso.inv_hom_id_assoc]
      rw [e]
      exact (phase_unitary _).symm
    refine ⟨w,fun X => modulus_positive (i.app X),?_⟩
    have t := u.transport k h
    rw [transport_eq k] at t
    exact t
  · rintro ⟨w,_,u⟩
    exact ⟨_,conjFunctorIso F w,u⟩

end CatLib.Unitary
