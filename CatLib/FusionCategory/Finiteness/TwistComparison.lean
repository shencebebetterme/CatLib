/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:41:06 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedComparison
public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Comparing twists along braided extensions

A natural automorphism of the identity is specified by scalars on
simples. Balancing can be checked after a faithful braided functor,
and descends to the target of an essentially surjective one.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

namespace TwistComparison
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]

def Balanced (a : 𝟭 C ≅ 𝟭 C) (X Y : C) : Prop :=
  a.hom.app (X ⊗ Y) = (doubleBraiding X Y).hom ≫ (a.hom.app X ⊗ₘ a.hom.app Y)

theorem balanced_iso {a : 𝟭 C ≅ 𝟭 C} {X Y U V : C} (i : X ≅ U) (j : Y ≅ V)
    (h : Balanced a X Y) : Balanced a U V := by
  apply (cancel_epi (i.hom ⊗ₘ j.hom)).mp
  have eq (f : X ⟶ U) : f ≫ a.hom.app U = a.hom.app X ≫ f := a.hom.naturality f
  have eq' (f : Y ⟶ V) : f ≫ a.hom.app V = a.hom.app Y ≫ f := a.hom.naturality f
  have natural : (i.hom ⊗ₘ j.hom) ≫ a.hom.app (U ⊗ V) = a.hom.app (X ⊗ Y) ≫ (i.hom ⊗ₘ j.hom) :=
    a.hom.naturality _
  unfold Balanced at h
  simp only [natural,h,doubleBraiding,Iso.trans_hom,Category.assoc,
    braiding_naturality_assoc,tensorHom_comp_tensorHom,eq,eq']

theorem balanced_iff (F : C ⥤ D) [F.Braided] [F.Faithful] (a : 𝟭 C ≅ 𝟭 C) (b : 𝟭 D ≅ 𝟭 D)
    (h : ∀ X, F.map (a.hom.app X) = b.hom.app (F.obj X)) (X Y : C) :
    Balanced a X Y ↔ Balanced b (F.obj X) (F.obj Y) := by
  unfold Balanced
  have e : μ F X Y ≫ b.hom.app (F.obj (X ⊗ Y)) =
      b.hom.app (F.obj X ⊗ F.obj Y) ≫ μ F X Y := b.hom.naturality _
  rw [← F.map_injective.eq_iff,← cancel_epi (μ F X Y),F.map_comp,μ_map_doubleBraiding_assoc,
    ← μ_natural,h,h,h,e,← Category.assoc]
  exact cancel_mono _

end TwistComparison

namespace BraidedBaseChange
variable {K k : Type} [Field K] [Field k] [IsAlgClosed K] [IsAlgClosed k]
    {B C : Type 1} [Category.{0} B] [Category.{0} C]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C] (a : BraidedBaseChange K k B C)

theorem simple_iff (X : B) : Simple X ↔ Simple (a.F.obj X) := by
  constructor
  · intro h
    exact (IsMultifusionCategory.semisimple (k := k) _).simple_of_end_finrank_one k
      ((a.finrank _ _).symm.trans (finrank_endomorphism_simple_eq_one K X))
  · intro h
    exact (IsMultifusionCategory.semisimple (k := K) _).simple_of_end_finrank_one K
      ((a.finrank _ _).trans (finrank_endomorphism_simple_eq_one k _))

/-- Isomorphic images of simples imply isomorphic sources. -/
theorem iso_of_simple {X Y : B} [Simple X] [Simple Y] (i : a.F.obj X ≅ a.F.obj Y) :
    Nonempty (X ≅ Y) := by
  let := (a.simple_iff X).mp inferInstance
  have pos : 0 < Module.finrank K (X ⟶ Y) := by
    rw [a.finrank]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨i.hom,by
      intro h
      exact id_nonzero _ (by simpa [h] using i.hom_inv_id.symm)⟩
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

end BraidedBaseChange

namespace TwistComparison
variable (k : Type) [Field k] [IsAlgClosed k] {C : Type 1} [Category.{0} C]
    [FusionCategory k C] (u : SimpleClass C → kˣ)

/-- Natural automorphism with prescribed eigenvalues. -/
def eigen : 𝟭 C ≅ 𝟭 C :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (𝟭 C) (𝟭 C)
    (fun i => TensorIdentityAut.scalarIso k (u i) i.rep)

theorem eigen_app (i : SimpleClass C) : (eigen k u).hom.app i.rep = (u i : k) • 𝟙 i.rep :=
  Semisimple.isoOfSimpleComponents_hom_app k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (𝟭 C) (𝟭 C)
    (fun j => TensorIdentityAut.scalarIso k (u j) j.rep) i

end TwistComparison
end CatLib
