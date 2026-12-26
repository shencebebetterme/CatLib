/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A free simplicial set with boundary fillers computes the homotopy fixed points.
-/
public import Canon.Lemmas.HigherCat.FixedPointMapHomotopy
public import Canon.Lemmas.HigherCat.FreeEquivariantLift
public import Canon.Lemmas.HigherCat.UniversalSpaceFiller

@[expose] public section
/-! # Homotopy fixed points do not depend on the model of the universal space -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The identity of a simplicial set with an action, as an equivariant map. -/
def equivariantHom.idVertex (G P : SSet.{u}) [GrpObj G] [ModObj G P] :
    (equivariantHom G P P).toSSet _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (𝟙 P), fun _ _ _ _ => rfl⟩

/-- Restriction along the identity is the identity. -/
theorem equivariantHom.precomp_idVertex :
    equivariantHom.precomp (Y := Y) (equivariantHom.idVertex G P) = 𝟙 _ := by
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Restricting along two equivariant maps in turn is restricting along their composite. -/
theorem equivariantHom.precomp_comp {P' P'' : SSet.{u}} [ModObj G P'] [ModObj G P'']
    (a : (equivariantHom G P' P).toSSet _⦋0⦌) (b : (equivariantHom G P'' P').toSSet _⦋0⦌) :
    equivariantHom.precomp (Y := Y) a ≫ equivariantHom.precomp b =
      equivariantHom.precomp ((equivariantHom.precomp b).app (op ⦋0⦌) a) := by
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun d => ?_))
  ext p
  rfl

/-- Restrictions along the ends of an edge of equivariant maps are homotopic. -/
theorem equivariantHom.mk_precomp_eq {P' : SSet.{u}} [ModObj G P']
    {v v' : (equivariantHom G P' P).toSSet _⦋0⦌} (e : SSet.Edge v v') :
    HomotopyClass.mk (equivariantHom.precomp (Y := Y) v) =
      HomotopyClass.mk (equivariantHom.precomp v') := by
  obtain ⟨H, h₀, h₁⟩ := equivariantHom.exists_homotopy_precomp (Y := Y) e
  exact HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end HigherCat
