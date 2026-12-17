/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:37:38 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Semisimplicity for holonomy equations

In a semisimple hom category, a collection of equations between natural
transformations of additive functors cuts out precisely the full subcategory
on the simples satisfying the equations. This is the local semisimplicity
step in Décoppet–Xu, §2.3 (https://arxiv.org/abs/2307.02843).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Local
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F G : C ⥤ D} (α β : F ⟶ G)

omit [Abelian D] in
private theorem map_mono_of_simple {i : SimpleClass C} {X : C} (ss : IsFiniteSemisimple X)
    (a : i.rep ⟶ X) (ha : a ≠ 0) (T : C ⥤ D) : Mono (T.map a) := by
  obtain ⟨n,v,⟨e⟩⟩ := ss.exists_rep_decomposition
  have nz : ∃ j, a ≫ e.hom ≫ biproduct.π (fun j => (v j).rep) j ≠ 0 := by
    by_contra! h
    apply ha
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro j
    simp [Category.assoc, h]
  obtain ⟨j,hj⟩ := nz
  let := isIso_of_hom_simple hj
  have h := T.map_isIso (a ≫ e.hom ≫ biproduct.π (fun l => (v l).rep) j)
  rw [T.map_comp] at h
  exact mono_of_mono (T.map a) (T.map (e.hom ≫ biproduct.π (fun l => (v l).rep) j))

/-- Testing a pair of pastings on a semisimple object is equivalent
to testing them on each of its simple constituents. -/
theorem equal_on_summands [F.Additive] {X : C} (ss : IsFiniteSemisimple X) :
    α.app X = β.app X ↔
      ∀ i : SimpleClass C, (∃ a : i.rep ⟶ X, a ≠ 0) → α.app i.rep = β.app i.rep := by
  constructor
  · rintro h i ⟨a,ha⟩
    let := map_mono_of_simple ss a ha G
    exact (cancel_mono (G.map a)).mp (by rw [← α.naturality, ← β.naturality, h])
  · intro h
    apply Semisimple.map_ext_simple F ss
    intro i a
    by_cases ha : a = 0
    · simp [ha]
    rw [α.naturality, β.naturality, h i ⟨a,ha⟩]

/-- A condition detected on simple summands. -/
def Detected (P : ObjectProperty C) : Prop :=
  P = simpleSupport {i : SimpleClass C | P i.rep}

/-- The common equalizer of any family of locality squares. -/
theorem detected_of_equations (ss : ∀ X : C, IsFiniteSemisimple X)
    {ι : Type*} (L R : ι → C ⥤ D) [∀ i, (L i).Additive]
    (u v : ∀ i, L i ⟶ R i) :
    Detected (fun X => ∀ i, (u i).app X = (v i).app X) := by
  funext X
  apply propext
  constructor
  · exact fun h j hj i => (equal_on_summands (u i) (v i) (ss X)).mp (h i) j hj
  · exact fun h i => (equal_on_summands (u i) (v i) (ss X)).mpr fun j hj => h j hj i

namespace Detected
variable {P : ObjectProperty C} (p : Detected P) (ss : ∀ X : C, IsFiniteSemisimple X)

include p in
theorem containsZero : P.ContainsZero := by rw [show P = _ from p]; infer_instance

include p in
theorem subobjects : P.IsClosedUnderSubobjects := by rw [show P = _ from p]; infer_instance

include p in
theorem products : P.IsClosedUnderFiniteProducts := by rw [show P = _ from p]; infer_instance

include p ss in
theorem quotients : P.IsClosedUnderQuotients := by
  let (i : SimpleClass C) : Projective i.rep := projective_of_semisimple ss _
  rw [show P = _ from p]
  infer_instance

section
variable [P.ContainsZero] [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
  [P.IsClosedUnderFiniteProducts]

include p ss in
/-- The equation-defined hom category is semisimple. -/
theorem semisimple (X : P.FullSubcategory) : IsFiniteSemisimple X := by
  obtain ⟨S, e⟩ : ∃ S, P = simpleSupport S := ⟨_, p⟩
  subst P
  let (i : SimpleClass C) : Projective i.rep := projective_of_semisimple ss _
  exact simpleSupport.semisimple S ss X

include p ss in
/-- Finiteness and the linear structure descend to the admissible 1-cells. -/
theorem finite (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C] :
    FiniteAbelianCategory k P.FullSubcategory := by
  obtain ⟨S, e⟩ : ∃ S, P = simpleSupport S := ⟨_, p⟩
  subst P
  let (i : SimpleClass C) : Projective i.rep := projective_of_semisimple ss _
  exact simpleSupport.finiteAbelian S k ss

include p ss in
/-- Labels of admissible simples, with no additional choices of structure. -/
def simpleEquiv : SimpleClass P.FullSubcategory ≃ {i : SimpleClass C // P i.rep} := by
  let (i : SimpleClass C) : Projective i.rep := projective_of_semisimple ss _
  let S := {i : SimpleClass C | P i.rep}
  have aux : ∀ (Q : ObjectProperty C) [Q.ContainsZero] [Q.IsClosedUnderSubobjects]
      [Q.IsClosedUnderQuotients] [Q.IsClosedUnderFiniteProducts],
      Q = simpleSupport S → SimpleClass Q.FullSubcategory ≃ S := by
    intro Q _ _ _ _ he
    subst Q
    exact simpleSupport.simpleEquiv S
  exact aux P p

end
end Detected
end CatLib.TwoCategory.Local
