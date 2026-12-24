/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:20:55 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution
public import CatLib.CategoryTheory.Homological.Bar.Interchange
public import CatLib.CategoryTheory.LinearAdjunction

/-! # The adjunction on bar cochain complexes

An interchange isomorphism for a left adjoint moves that adjoint
across the bar Hom complex, compatibly with each differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
  {G : C ⥤ C} {F : D ⥤ D} {H : C ⥤ D} {K : D ⥤ C}
  {ε : G ⟶ 𝟭 C} {σ : F ⟶ 𝟭 D} [Preadditive C] [Preadditive D]
  (k : Type*) [CommRing k] [Linear k C] [Linear k D] [H.Additive] [H.Linear k]

namespace Interchange

variable (p : Interchange ε σ H) (a : H ⊣ K) (X : C) (Y : D) (n : ℕ)

/-- Move the right adjoint out of the target of the bar cochains. -/
def adjoint :
    (term G (n+1) X ⟶ K.obj Y) ≃ₗ[k] (term F (n+1) (H.obj X) ⟶ Y) :=
  (LinearAdjunction.homEquiv k a _ Y).trans
    (Linear.homCongr k (p.iterate (n+1) X).symm (Iso.refl Y))

theorem adjoint_apply (f : term G (n+1) X ⟶ K.obj Y) :
    p.adjoint k a X Y n f = (p.iterate (n+1) X).hom ≫ H.map f ≫ a.counit.app Y := by
  change ((p.iterate (n+1) X).hom ≫ (a.homEquiv _ _).symm f) ≫ 𝟙 _ = _
  rw [comp_id, Adjunction.homEquiv_counit]

theorem adjoint_d (f : term G (n+1) X ⟶ K.obj Y) :
    d σ (n+1) (H.obj X) ≫ p.adjoint k a X Y n f =
      p.adjoint k a X Y (n+1) (d ε (n+1) X ≫ f) := by
  rw [adjoint_apply, adjoint_apply, H.map_comp, assoc, p.differential_assoc]

/-- The isomorphism of bar complexes induced by the adjunction. -/
def adjointIso :
    complex ε X k (K.obj Y) ≅ complex σ (H.obj X) k Y :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (p.adjoint k a X Y i).toModuleIso)
    (by
      intro i j h
      change i+1 = j at h
      subst j
      simp only [complex, Augmented.complex, CochainComplex.of_d]
      ext f : 2
      exact p.adjoint_d k a X Y i f)

end Interchange

end CatLib.Bar
