/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:39:23 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.CategoryTheory.Semisimple.SimpleClasses
import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # Passing between groups of simple objects and group fusion rules

A based-ring identification with a group ring recovers the tensor product of
the corresponding representatives. Conversely, a group of simple objects
computes the structural coefficients of the actual Grothendieck ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsGroupOfSimples

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] {C : Type*} [Category* C] [MonoidalCategory C]
  [Limits.HasZeroMorphisms C] {x : G → C} (hx : IsGroupOfSimples x)

/-- The group labels give a bijection with the simple isomorphism classes. -/
def labels : G ≃ SimpleClass C :=
  SimpleClass.equivOfRepresentatives x hx.simple (fun _ _ h => hx.eq_of_iso h.some)
    hx.exists_iso

def repIso (g : G) : (hx.labels g).rep ≅ x g :=
  let := hx.simple g
  SimpleClass.repOfIso (x g)

def productIso (a b : G) : (hx.labels a).rep ⊗ (hx.labels b).rep ≅ (hx.labels (a*b)).rep :=
  (hx.repIso a ⊗ᵢ hx.repIso b) ≪≫ (hx.tensor_iso a b).some ≪≫ (hx.repIso (a*b)).symm

end CatLib.TensorCategory.IsGroupOfSimples

namespace CatLib.TensorCategory.IsGroupOfSimples

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {G : Type*} [Group G] (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C] {x : G → C} (hx : IsGroupOfSimples x)

omit [IsAlgClosed k] in
theorem labels_one : hx.labels 1 = fusionUnitClass k :=
  SimpleClass.eq_of_iso (hx.repIso 1 ≪≫ (hx.unit_iso (FusionCategory.simpleUnit k)).some ≪≫
    (fusionUnitClassRepIso k).symm)

variable [DecidableEq G]

theorem rule (a b c : G) :
    categoryRule k C (hx.labels a) (hx.labels b) (hx.labels c) = FusionTable.ofMul G a b c := by
  classical
  let := AdmitsFusion.ofExisting k C
  rw [categoryRule, fusionMultiplicity,
    (Linear.homCongr k (Iso.refl _) (hx.productIso a b)).finrank_eq,
    SimpleClass.finrank_hom_out k (AdmitsLocallyFinite.exists_eq_smul_id_of_simple k)]
  exact if_congr (hx.labels.apply_eq_iff_eq.trans eq_comm) rfl rfl

include hx in
theorem relabels : FusionTable.Relabels (FusionTable.ofMul G) (categoryRule k C) :=
  ⟨hx.labels, fun a b c => (hx.rule k a b c).symm⟩

/-- A group-ring fusion rule turns the numbered simple objects of a fusion
category into a group of simples. The multiplication multiplicities alone
suffice to produce the tensor isomorphisms. -/
theorem of_rule [Finite G] (e : G ≃ SimpleClass C)
    (h : ∀ a b c, FusionTable.ofMul G a b c = categoryRule k C (e a) (e b) (e c)) :
    IsGroupOfSimples (fun a => (e a).rep) := by
  classical
  let := SimpleClass.fintype k C
  refine of_simple_unit (FusionCategory.simpleUnit k) (fun _ => inferInstance) ?_ ?_
  · intro X hX
    refine ⟨e.symm (SimpleClass.of X), ?_, fun a ha => e.eq_symm_apply.mpr ?_⟩
    · simp only [e.apply_symm_apply]
      exact ⟨(SimpleClass.repOfIso X).symm⟩
    · exact SimpleClass.eq_of_iso (ha.some.symm ≪≫ (SimpleClass.repOfIso X).symm)
  · intro a b
    apply iso_of_simple_multiplicities k _ (e (a*b))
    intro i
    obtain ⟨c,rfl⟩ := e.surjective i
    exact (h a b c).symm.trans (if_congr (eq_comm.trans e.apply_eq_iff_eq.symm) rfl rfl)

theorem nonempty_iff_relabels [Finite G] :
    (∃ f : G → C, IsGroupOfSimples f) ↔
      FusionTable.Relabels (FusionTable.ofMul G) (categoryRule k C) :=
  ⟨fun ⟨_,h⟩ => h.relabels k, fun ⟨e,h⟩ => ⟨_,of_rule k e h⟩⟩

end CatLib.TensorCategory.IsGroupOfSimples
