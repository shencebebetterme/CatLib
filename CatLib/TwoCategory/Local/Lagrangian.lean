/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:29:28 +08:00
-/
module

public import CatLib.TwoCategory.Local.Recognition
public import CatLib.TwoCategory.Local.Connected
public import CatLib.TwoCategory.Local.TwoVect.InternalSplitting

/-! # Underlying biequivalence in the Lagrangian test

Décoppet–Xu, Definition 3.3.1 and Example 3.3.2. In 2Vect, we
characterize the underlying biequivalence to 2Vect by nondegeneracy
together with connectedness of the local bicategory. The comparison
sends the regular module to a category equivalent to Vec. Equipping
it with a braided monoidal structure is a further problem.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

namespace BraidedModCat
variable {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- Realize the underlying biequivalence by sending a braided module
to the category of local functors out of the regular module. -/
def trivialization (conn : Connected (BraidedModCat.{u,u+1} k C))
    (nd : IsMugerNondegenerate C) :
    Biequivalence (BraidedModCat.{u,u+1} k C) (TwoVect.{u,u+1} k) := by
  let : SimpleObject (regular k C) := (simple_regular_iff k C).mpr (FusionCategory.simpleUnit k)
  exact Comparison.twoVectOfGenerator k (regular k C) finiteSums (regular_generates conn)
    ((rankOne_iff k C).mpr nd)

/-- This version of the criterion involves only the braiding of the
input and transparent objects inside simple module categories. -/
theorem biequivalence_iff :
    Nonempty (Biequivalence (BraidedModCat.{u,u+1} k C) (TwoVect.{u,u+1} k)) ↔
      IsMugerNondegenerate C ∧ ∀ M : BraidedModCat.{u,u+1} k C, SimpleObject M →
        ∃ m : M.base, M.transparent m ∧ ¬ Limits.IsZero m :=
  ⟨fun ⟨e⟩ => ⟨nondegenerate_of_biequivalence e,
     connected_iff.mp (connected_of_biequivalence_twoVect e)⟩,
   fun h => ⟨trivialization (connected_iff.mpr h.2) h.1⟩⟩

end BraidedModCat

namespace LocalModule
variable {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [RigidCategory A.carrier]
    [MonoidalPreadditive A.carrier] [IsFusionCategory k A.carrier] [BraidedCategory A.carrier]
attribute [local instance] fusion

/-- Recognition directly in the bicategory whose objects carry a global
holonomy on the Deligne product. No global splitting assumption is used. -/
def trivialization (conn : Connected (LocalModule A)) (nd : IsMugerNondegenerate A.carrier) :
    Biequivalence (LocalModule A) (TwoVect.{u,u+1} k) := by
  let : SimpleObject (regular (A := A)) :=
    (simple_regular_iff (A := A)).mpr (FusionCategory.simpleUnit k)
  exact Comparison.twoVectOfConnected k (regular (A := A)) hasFiniteSums
    hasSimpleDecompositions conn ((rankOne_iff (A := A)).mpr nd)

/-- Both the regular-loop obstruction and connectedness are necessary.
Together they suffice for the underlying bicategories. -/
theorem biequivalence_iff :
    Nonempty (Biequivalence (LocalModule A) (TwoVect.{u,u+1} k)) ↔
      Connected (LocalModule A) ∧ IsMugerNondegenerate A.carrier :=
  ⟨fun ⟨e⟩ => ⟨connected_of_biequivalence_twoVect e, nondegenerate_of_biequivalence e⟩,
    fun h => ⟨trivialization h.1 h.2⟩⟩

/-- The regular object goes to the rank-one 2-vector space. -/
def regularToVec (conn : Connected (LocalModule A)) (nd : IsMugerNondegenerate A.carrier) :
    Bicategory.Equivalence ((trivialization conn nd).functor.obj (regular (A := A))) (vect k) :=
  ((TwoVect.simple_iff_equivalent_vect _).mp
    (((trivialization conn nd).simpleObject_iff _).mp
      ((simple_regular_iff (A := A)).mpr (FusionCategory.simpleUnit k)))).some

/-- In this case splitting completeness of ordinary modules suffices
for global finite semisimplicity, without a separate orbit bound. -/
theorem finiteSemisimple_of_connected (conn : Connected (LocalModule A))
    (nd : IsMugerNondegenerate A.carrier)
    (split : IsCondensationComplete (ModCat.{u,u+1} k A.carrier)) :
    FiniteSemisimple k (LocalModule A) := by
  let : SimpleObject (regular (A := A)) :=
    (simple_regular_iff (A := A)).mpr (FusionCategory.simpleUnit k)
  exact {
    complete := ⟨hasFiniteSums, condensationComplete split⟩
    decomposition := hasSimpleDecompositions
    finiteSimples := conn.finiteSimpleObjects_of_rank_one k (regular (A := A))
      ((rankOne_iff (A := A)).mpr nd) }

end LocalModule
end CatLib.TwoCategory.TwoVect
