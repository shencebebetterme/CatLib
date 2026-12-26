/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Semisimple.Induction.Fusion
public import CatLib.TensorCategory.Center.Semisimple.Induction.Twist
public import CatLib.TensorCategory.MuegerCentre.Families

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Modularity of the centre of a spherical fusion category -/

open CategoryTheory MonoidalCategory Limits Module

namespace CatLib.FusionCategory.Center
open CategoryTheory.Center

universe w v u

/-- With the ribbon structure of the centre, the pivotal structure of the twist is the inherited
one. -/
theorem ribbonCategory_pivotalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalStructure C] [Preadditive C] [MonoidalPreadditive C] [TraceSpherical C]
    (h : IsNondegenerateSpherical C) :
    (letI := ribbonCategory h; RibbonCategory.pivotalCategory) =
      (inferInstance : PivotalStructure (Center C)) := by
  let := ribbonCategory h
  have ext : ∀ {P Q : PivotalStructure (Center C)}, P.iso = Q.iso → P = Q := by
    rintro ⟨p, _⟩ ⟨q, _⟩ rfl
    rfl
  apply ext
  apply Iso.ext
  exact NatTrans.ext (funext fun X => balancing_comp_drinfeldMorphism X)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] [TraceSpherical C] [IsFusionCategory k C]
  [IsFusionCategory k (Center C)]

include k in
/-- The Müger centre of the centre is trivial. -/
theorem hasTrivialMuegerCentre : HasTrivialMuegerCentre (Center C) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.schur k (C := Center C)
  have := simple_unit k (C := Center C)
  obtain ⟨u, e, -, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  refine hasTrivialMuegerCentre_of_simple fun W _ hW => ?_
  obtain ⟨hhom, n, a, v, htot⟩ := exists_total_of_muegerCentre hI W hW
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero W (Center.Hom.ext ?_)
    change 𝟙 W.1 = 0
    rw [← htot]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, comp_zero]
  obtain ⟨f, hf⟩ := hhom (v j)
  have : IsIso f := isIso_of_hom_simple fun h => hj (by rw [← hf, h]; rfl)
  exact ⟨(asIso f).symm⟩

end CatLib.FusionCategory.Center
