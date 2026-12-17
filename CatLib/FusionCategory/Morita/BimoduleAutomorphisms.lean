/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:20:32 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleCenterEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-!
# Bimodule symmetries of an invertible interface

When `M` admits a two-sided inverse, every bimodule endofunctor of `M` is
a translation `m ↦ Z · m` for a central object `Z` unique up to isomorphism.
The bimodule autoequivalences correspond exactly to the invertible `Z`.
In particular, `Inv(Z(C))` is the group of bimodule symmetries up to isomorphism.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] linearModule
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}

local notation "B" => BimoduleFunctor C D M.carrier M.carrier
namespace HasInverse

/-- For an invertible interface the action `Z ↦ (Z · −)` is a tensor equivalence
between the Drinfeld center and bimodule endofunctors. -/
theorem centralEndofunctor_isEquivalence (h : M.HasInverse) :
    M.centralEndofunctor.IsEquivalence := by
  let := h.rightActionDual_isEquivalence
  let s := Classical.choice (h.moritaDual.nonempty_simples M.semisimple)
  exact M.centralEndofunctor_isEquivalence s.rep (Simple.not_isZero s.rep)

/-- The actual equivalence on objects and natural transformations. -/
def bimoduleEndEquivalence (h : M.HasInverse) : Center C ≌ Bᴹᵒᵖ :=
  letI := h.centralEndofunctor_isEquivalence
  M.centralEndofunctor.asEquivalence

instance (h : M.HasInverse) : h.bimoduleEndEquivalence.functor.Monoidal :=
  show M.centralEndofunctor.Monoidal from inferInstance

/-- The group isomorphism `Inv(Z(C)) ≃* Aut_{C-D}(M)`. On the right,
units of the skeleton are bimodule equivalence classes under composition. -/
def bimoduleAutomorphismEquiv (h : M.HasInverse) :
    (Skeleton (Center C))ˣ ≃* (Skeleton Bᴹᵒᵖ)ˣ :=
  Units.mapEquiv (Skeleton.mulEquiv h.bimoduleEndEquivalence)

variable (h : M.HasInverse)
include h

/-- A bimodule intertwiner `Z · − ⟶ W · −` comes from a unique map in `Z(C)`. -/
theorem existsUnique_central_map {Z W : Center C}
    (a : (M.centralEndofunctor.obj Z).unmop ⟶ (M.centralEndofunctor.obj W).unmop) :
    ∃! f : Z ⟶ W, ∀ m : M.carrier, f.f ⊵ₗ m = a.hom.app m := by
  let := h.centralEndofunctor_isEquivalence
  let F := M.centralEndofunctor
  refine ⟨F.preimage a.mop, fun m => ?_, ?_⟩
  · exact congrArg (fun t => t.unmop.hom.app m) (F.map_preimage a.mop)
  · intro f eq
    apply F.map_injective
    rw [F.map_preimage]
    exact Quiver.Hom.unmop_inj (BimoduleFunctor.Hom.ext (NatTrans.ext (funext eq)))

/-- The translations by `Z` and `W` are isomorphic as bimodule functors
if and only if the central objects are isomorphic. -/
theorem central_iso_iff (Z W : Center C) :
    Nonempty ((M.centralEndofunctor.obj Z).unmop ≅ (M.centralEndofunctor.obj W).unmop) ↔
      Nonempty (Z ≅ W) := by
  let := h.centralEndofunctor_isEquivalence
  exact ⟨fun ⟨i⟩ => ⟨M.centralEndofunctor.preimageIso i.mop⟩,
    fun ⟨i⟩ => ⟨(M.centralEndofunctor.mapIso i).unmop⟩⟩

/-- Classification of all actual bimodule endofunctors by the center. -/
theorem exists_central_translation (T : B) :
    ∃ Z : Center C, Nonempty ((M.centralEndofunctor.obj Z).unmop ≅ T) := by
  let := h.centralEndofunctor_isEquivalence
  exact ⟨_, ⟨(M.centralEndofunctor.objObjPreimageIso (mop T)).unmop⟩⟩

/-- Restricting to equivalences gives exactly the invertible central objects. -/
theorem exists_invertible_translation (T : BimoduleCategoryEquivalence C D M.carrier M.carrier) :
    ∃ Z : Center C, IsTensorInvertible Z ∧
      Nonempty ((M.centralEndofunctor.obj Z).unmop ≅ T.functor) := by
  let := h.centralEndofunctor_isEquivalence
  obtain ⟨Z,⟨i⟩⟩ := h.exists_central_translation T.functor
  have a := (BimoduleFunctor.invertible_iff_equivalence T.functor).mpr ⟨T,rfl⟩
  exact ⟨Z, (isTensorInvertible_map_iff M.centralEndofunctor Z).mp
    ((isTensorInvertible_mop_iff _).mpr (a.of_iso i.symm)), ⟨i⟩⟩

end HasInverse

/-- Translation by any invertible central object is an autoequivalence
of the bimodule, without requiring the bimodule to be invertible. -/
theorem centralEndofunctor_equivalence {k : Type*} [Field k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory k C D) {Z : Center C} (z : IsTensorInvertible Z) :
    ∃ e : BimoduleCategoryEquivalence C D M.carrier M.carrier,
      e.functor = (M.centralEndofunctor.obj Z).unmop :=
  (BimoduleFunctor.invertible_iff_equivalence _).mp
    ((isTensorInvertible_mop_iff _).mp (z.map M.centralEndofunctor))

end CatLib.FiniteSemisimpleBimoduleCategory
