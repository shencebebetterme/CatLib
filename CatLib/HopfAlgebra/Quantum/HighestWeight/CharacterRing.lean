/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:50:45 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.TypeOneCategory
public import CatLib.HopfAlgebra.Quantum.HighestWeight.ExactCharacter
public import CatLib.CategoryTheory.Monoidal.Grothendieck

/-! # The formal character homomorphism

The character of an ordinary type-one representation takes values in the
group ring of integral weights. We recover its coordinates using injectivity
of the map from integral weights into integral forms on the root lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ModuleRep GrothendieckRing
set_option backward.isDefEq.respectTransparency false

universe u
variable {k I : Type u} [Field k] (D : Datum k I)

/-- The change of coordinates from fundamental weights to torus exponents. -/
def weightEmbedding :
    AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ ((I →₀ ℤ) →+ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    (⟨⟨D.weight, D.weight_zero⟩, D.weight_add⟩ : (I → ℤ) →+ ((I →₀ ℤ) →+ ℤ))

theorem weightEmbedding_injective : Function.Injective (weightEmbedding D) :=
  AddMonoidAlgebra.mapDomain_injective D.weight_injective

namespace FiniteTypeOne

variable {D} {X Y : FiniteModuleRep k (U D)}

theorem rootCharacter_iso (e : X ≅ Y) :
    rootCharacter D X.ρ = rootCharacter D Y.ρ := by
  apply character_congr
  exact { rootMap e.hom with
    invFun := rootMap e.inv
    left_inv := fun x => by
      obtain ⟨x, rfl⟩ := (Action.of _).surjective x
      exact congrArg (fun f : X ⟶ X => f.hom.hom x) e.hom_inv_id
    right_inv := fun y => by
      obtain ⟨y, rfl⟩ := (Action.of _).surjective y
      exact congrArg (fun f : Y ⟶ Y => f.hom.hom y) e.inv_hom_id }

/-- Additivity on a short exact sequence in the type-one subcategory. -/
theorem rootCharacter_shortExact (hq : ¬ IsOfFinOrder D.q)
    {S : ShortComplex (FiniteTypeOne D)} (h : S.ShortExact) :
    rootCharacter D S.X₂.obj.ρ = rootCharacter D S.X₁.obj.ρ + rootCharacter D S.X₃.obj.ρ := by
  have := preservesFiniteLimits D hq
  have := preservesFiniteColimits D hq
  let F := (ordinaryTypeOne D).ι ⋙ FiniteModuleRep.forget k (U D)
  have he := h.map_of_exact F
  have hi : Function.Injective S.f.hom.hom.hom :=
    (ModuleCat.mono_iff_injective _).mp he.mono_f
  have hs : Function.Surjective S.g.hom.hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp he.epi_g
  have hfin (X : FiniteTypeOne D) : FiniteDimensional k (Action (rootAction D X.obj.ρ)) :=
    Module.Finite.equiv (Action.of _)
  refine character_exact (f := rootMap S.f.hom) (g := rootMap S.g.hom) hq
    (typeOne_action_iff.mp S.X₂.property) ?_ ?_ ?_
  · intro x y h
    exact hi h
  · exact hs
  · intro x
    constructor
    · exact (ShortComplex.moduleCat_exact_iff _).mp he.exact x
    · rintro ⟨v, rfl⟩
      exact congrArg (fun f => f.hom.hom.hom v) S.zero

variable (hq : ¬ IsOfFinOrder D.q)

include hq in
theorem rootCharacter_mem (X : FiniteTypeOne D) :
    ∃ z, weightEmbedding D z = rootCharacter D X.obj.ρ := by
  obtain ⟨n, b, x, hb⟩ := (typeOne_iff_basis D X.obj.ρ).mp X.property
  refine ⟨∑ j, AddMonoidAlgebra.single (x j) (1 : ℤ), ?_⟩
  rw [map_sum, rootCharacter_eq_sum hq b x hb]
  exact Finset.sum_congr rfl fun j _ => AddMonoidAlgebra.mapDomain_single

/-- The character of an object, indexed by integral weights. -/
def formalCharacter (X : FiniteTypeOne D) : AddMonoidAlgebra ℤ (I → ℤ) :=
  (rootCharacter_mem hq X).choose

@[simp] theorem weightEmbedding_formalCharacter (X : FiniteTypeOne D) :
    weightEmbedding D (formalCharacter hq X) = rootCharacter D X.obj.ρ :=
  (rootCharacter_mem hq X).choose_spec

theorem formalCharacter_tensor (X Y : FiniteTypeOne D) :
    formalCharacter hq (X ⊗ Y) = formalCharacter hq X * formalCharacter hq Y := by
  apply weightEmbedding_injective D
  rw [map_mul, weightEmbedding_formalCharacter, weightEmbedding_formalCharacter,
    weightEmbedding_formalCharacter]
  exact rootCharacter_tensorRep (ρ := X.obj.ρ) (σ := Y.obj.ρ) hq X.property Y.property

theorem formalCharacter_unit :
    formalCharacter hq (𝟙_ (FiniteTypeOne D)) = 1 := by
  apply weightEmbedding_injective D
  rw [map_one, weightEmbedding_formalCharacter]
  change rootCharacter D (FiniteModuleRep.unit k (U D)).ρ = 1
  rw [rootCharacter_eq_sum hq (Module.Basis.singleton (Fin 1) k) (fun _ => 0)
    (fun _ => unit_weight D _)]
  rw [Fintype.sum_unique, CartanDatum.weight_zero]
  rfl

/-- The ordinary character homomorphism, defined over any field at generic parameter. -/
def characterRingHom :
    GrothendieckRing (FiniteTypeOne D) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
  GrothendieckRing.lift (formalCharacter hq)
    (fun e => by
      apply weightEmbedding_injective D
      rw [weightEmbedding_formalCharacter, weightEmbedding_formalCharacter]
      exact rootCharacter_iso ((ordinaryTypeOne D).ι.mapIso e))
    (fun S h => by
      apply weightEmbedding_injective D
      rw [map_add, weightEmbedding_formalCharacter, weightEmbedding_formalCharacter,
        weightEmbedding_formalCharacter]
      exact rootCharacter_shortExact hq h)
    (formalCharacter_tensor hq) (formalCharacter_unit hq)

@[simp] theorem characterRingHom_of (X : FiniteTypeOne D) :
    characterRingHom hq (of X) = formalCharacter hq X :=
  GrothendieckRing.lift_of _ _ _ _ _ _

end FiniteTypeOne
end CatLib.QuantumGroup
