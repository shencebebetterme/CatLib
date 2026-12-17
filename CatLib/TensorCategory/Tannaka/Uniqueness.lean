/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:33:47 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedCoalgebra
public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations

/-! # Uniqueness of symmetric fiber functors (EGNO 9.9.22(ii))

A common lift of the ordinary flip makes the mixed coalgebra cocommutative.
A character of its dual gives a monoidal transformation, which is invertible
by rigidity. Neither semisimplicity nor characteristic zero is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A monoidal transformation between strong monoidal functors on a right
rigid category is invertible, by compatibility with the transported pairings. -/
theorem isIso_of_monoidal {C D : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Category* D] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (a : F ⟶ G) [ha : NatTrans.IsMonoidal a] : IsIso a := by
  let : IsComonoidal a := {
    counit := by
      apply (cancel_epi (ε F)).mp
      rw [← Category.assoc, ha.unit, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
    tensor := fun X Y => by
      apply (cancel_epi (μ F X Y)).mp
      rw [← Category.assoc, ha.tensor, Category.assoc, Functor.Monoidal.μ_δ,
        Category.comp_id, Functor.Monoidal.μ_δ_assoc] }
  exact isIso_of_monoidal_comonoidal a

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] {F G : C ⥤ ModuleCat.{w} k}

namespace Representative
variable [F.Monoidal] (r : Representative F)

/-- Faithfulness of the second functor ensures that the mixed coalgebra
is nonzero. The representing object has a universal vector of counit one. -/
theorem mixed_nontrivial (hG : IsFiberFunctorBase k G) : Nontrivial (G.obj r.P) := by
  let := hG.faithful
  let := hG.preservesFiniteLimits
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  by_contra! h
  have hp : 𝟙 r.P = 0 := by
    apply G.map_injective
    ext
    exact Subsingleton.elim _ _
  have hz : r.point = 0 := by rw [point, hp, map_zero]
  let := r.coalgebra
  have h1 := r.point_groupLike.counit_eq_one
  rw [hz, map_zero] at h1
  exact zero_ne_one h1

include r in
/-- Existence from a represented functor. Only the second functor must
take finite-dimensional values. -/
theorem exists_monoidalIso [IsAlgClosed k] [RightRigidCategory C] [G.Monoidal]
    (hG : IsFiberFunctorBase k G) (hf : CommonFlip F G) :
    ∃ e : F ≅ G, e.hom.IsMonoidal := by
  let := hG.linear
  let := hG.preservesFiniteLimits
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let := hG.finite r.P
  let := r.mixed_nontrivial hG
  let := r.mixedCoalgebra G
  let := r.mixed_cocommutative G hf
  obtain ⟨g,hg⟩ := exists_groupLike (k := k) (Q := G.obj r.P)
  let := r.isMonoidal_transform G hg
  let := isIso_of_monoidal (r.transform G g)
  exact ⟨asIso (r.transform G g), r.isMonoidal_transform G hg⟩

end Representative

variable [IsAlgClosed k] [FiniteAbelianCategory k C] [RightRigidCategory C]

/-- Uniqueness under a common lift of the ordinary flip. -/
theorem CommonFlip.exists_monoidalIso [F.Monoidal] [G.Monoidal] (hf : CommonFlip F G)
    (hF : IsFiberFunctorBase k F) (hG : IsFiberFunctorBase k G) :
    ∃ e : F ≅ G, e.hom.IsMonoidal := by
  obtain ⟨r⟩ := Representative.exists_of_fiber F hF
  exact r.exists_monoidalIso hG hf

/-- EGNO 9.9.22(ii). Any two braided fiber functors on a right rigid finite
abelian category over an algebraically closed field are tensor-isomorphic. -/
theorem exists_monoidalIso_of_braided [BraidedCategory C] [F.Braided] [G.Braided]
    (hF : IsFiberFunctorBase k F) (hG : IsFiberFunctorBase k G) :
    ∃ e : F ≅ G, e.hom.IsMonoidal := by
  have hf : CommonFlip F G := fun X Y =>
    ⟨(β_ X Y).hom, Functor.LaxBraided.braided (F := F) X Y,
      Functor.LaxBraided.braided (F := G) X Y⟩
  exact hf.exists_monoidalIso hF hG

end CatLib.Tannaka
