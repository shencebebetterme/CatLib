/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Homological/Representation.
-/
module

public import CatLib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# Equivariant singular homology

For commuting actions by homeomorphisms, one action makes homology a module
over a monoid algebra. The other acts by linear endomorphisms over this algebra.
-/

open CategoryTheory

namespace AlgebraicTopology

universe w t v

/-- Functoriality on endomorphisms gives the linear action on singular homology
for any coefficient module. -/
noncomputable def singularHomologyAction {X : TopCat.{w}} {A : Type v} [CommRing A]
    (M : ModuleCat.{max w t} A) (k : ℕ) {G : Type*} [Monoid G] (ρ : G →* End X) :
    Representation A G (((singularHomologyFunctor (ModuleCat.{max w t} A) k).obj M).obj X) :=
  let F := (singularHomologyFunctor (ModuleCat.{max w t} A) k).obj M
  (ModuleCat.endRingEquiv _).toMonoidHom.comp ((F.mapEnd X).comp ρ)

variable (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (k : ℕ)

/-- The map on degree `k` homology induced by a self-map of `X`. -/
noncomputable def singularHomologyEnd (f : C(X, X)) :
    Module.End R (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of X)) :=
  (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map (TopCat.ofHom f)).hom

theorem singularHomologyEnd_id :
    singularHomologyEnd X R k (ContinuousMap.id X) = 1 := by
  unfold singularHomologyEnd
  rw [show TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) from rfl, CategoryTheory.Functor.map_id]
  rfl

theorem singularHomologyEnd_comp (f g : C(X, X)) :
    singularHomologyEnd X R k (f.comp g) =
      singularHomologyEnd X R k f ∘ₗ singularHomologyEnd X R k g := by
  unfold singularHomologyEnd
  rw [show TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f from rfl, Functor.map_comp]
  rfl

theorem singularHomologyEnd_eq_of_homotopic {f g : C(X, X)} (h : f.Homotopic g) :
    singularHomologyEnd X R k f = singularHomologyEnd X R k g := by
  unfold singularHomologyEnd
  rw [singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of R R) k
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h]

variable {X} {G H : Type*} [Monoid G] [Monoid H] (ρ : G →* (X ≃ₜ X))

/-- A topological action induces a linear representation on each homology group. -/
noncomputable def singularHomologyRepresentation :
    Representation R G (((singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of X)) :=
  singularHomologyAction (ModuleCat.of R R) k (X := TopCat.of X)
    { toFun := fun g => .of (TopCat.ofHom (ρ g : C(X, X)))
      map_one' := by rw [map_one]; rfl
      map_mul' := by intros; rw [map_mul]; rfl }

/-- A continuous equivariant map acts linearly over the monoid algebra. -/
noncomputable def singularHomologyEquivariantMap (f : C(X, X))
    (hf : ∀ a x, f (ρ a x) = ρ a (f x)) :
    Module.End (MonoidAlgebra R G) (singularHomologyRepresentation R k ρ).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := G)
    (V := (singularHomologyRepresentation R k ρ).asModule)
    (W := (singularHomologyRepresentation R k ρ).asModule)
    (singularHomologyEnd X R k f)
    (fun g v => by
      have h : f.comp (ρ g : C(X, X)) = (ρ g : C(X, X)).comp f :=
        ContinuousMap.ext fun x => hf g x
      have h' := congrArg (singularHomologyEnd X R k) h
      rw [singularHomologyEnd_comp, singularHomologyEnd_comp] at h'
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact LinearMap.congr_fun h' v)

theorem singularHomologyEquivariantMap_apply (f : C(X, X))
    (hf : ∀ a x, f (ρ a x) = ρ a (f x))
    (v : (singularHomologyRepresentation R k ρ).asModule) :
    singularHomologyEquivariantMap R k ρ f hf v = singularHomologyEnd X R k f v := rfl

/-- A second action commuting with the first acts by monoid-algebra endomorphisms. -/
noncomputable def singularHomologyCommutingAction (σ : H →* (X ≃ₜ X))
    (h : ∀ b a x, σ b (ρ a x) = ρ a (σ b x)) :
    H →* Module.End (MonoidAlgebra R G) (singularHomologyRepresentation R k ρ).asModule where
  toFun b := singularHomologyEquivariantMap R k ρ (σ b) (h b)
  map_one' := by
    ext v
    rw [singularHomologyEquivariantMap_apply, map_one]
    exact LinearMap.congr_fun (singularHomologyEnd_id X R k) v
  map_mul' b c := by
    ext v
    rw [singularHomologyEquivariantMap_apply, map_mul]
    exact LinearMap.congr_fun (singularHomologyEnd_comp X R k (σ b) (σ c)) v

end AlgebraicTopology
