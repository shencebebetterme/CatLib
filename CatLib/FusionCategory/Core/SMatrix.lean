/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:52:06 +08:00
-/
module

public import CatLib.FusionCategory.Core.Solvability
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.Models.FiniteGroupRepresentations.RulesSolvable
public import CatLib.Modular.SMatrixEquiv
public import CatLib.TensorCategory.Tannaka.DeligneClassification

/-! # Solvability from the S-matrix of the center

Natale, Theorem 5.6. Transfer a maximal Tannakian subcategory through
the positive lift to the center. The other side need only be symmetric.
After forgetting its parity the fusion rules suffice to test solvability.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits BraidedCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
local instance {A : Type u} [Group A] [Finite A] : NeZero (Nat.card A : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

/-- A solvable symmetric category with the fusion rules of Rep(G)
forces the group G to be solvable. -/
theorem FusionRulesEquiv.solvable_of_symmetric [FusionCategory k D] [SymmetricCategory D]
    (e : FusionRulesEquiv k (FDRep k G) D) (h : IsSolvableFusion k D) :
    Group.IsSolvable G := by
  obtain ⟨H,g,fin,u,hu,sq,⟨E⟩⟩ := exists_super_rep_equivalence_over k D
  let : BraidedCategory (FDRep k H) := (Tannaka.representationSymmetry k u hu sq).toBraidedCategory
  have a := h.of_full E.symm.equiv.functor
  let := (FiniteGroupRepresentations.solvable_iff k H).mp a
  exact (e.trans (FusionRulesEquiv.ofEquivalence k E.equiv)).solvable_group

section
variable [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    {r : RibbonStructure C} {s : RibbonStructure D}

/-- Every Tannakian subcategory on the source side has solvable
presenting group when the target is solvable. -/
theorem SMatrixEquiv.solvable_group (e : SMatrixEquiv k r s) (hm : r.IsModular k)
    (h : IsSolvableFusion k D) (j : LinearBraidedEmbedding k (FDRep k G) C) :
    Group.IsSolvable G := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  let S := FusionImage.classes k j.F j.ff
  let f := e.rules hm
  let T := f.symm.pull S
  have eq : S = f.pull T := by
    apply SetLike.ext
    intro i
    change S.mem i ↔ S.mem (f.labels.symm (f.labels i))
    rw [Equiv.symm_apply_apply]
  have sym : S ≤ S.centralizer := (FusionSeries.image_even j).1
  have ht : T ≤ T.centralizer := by
    rw [eq,e.centralizer hm] at sym
    intro i hi
    obtain ⟨x,rfl⟩ := f.labels.surjective i
    exact sym (x := x) hi
  let := T.inheritedSymmetry ht
  let a := (FusionRulesEquiv.ofImage k j.F j.ff).trans (f.restrict S T eq)
  exact a.solvable_of_symmetric (h.subcategory T)

end

attribute [local instance] centerRigid FusionCategory.center
local instance braidedCenter {A : Type (u+1)} [Category.{u} A] [FusionCategory k A] :
    BraidedFusionCategory k (Center A) := BraidedFusionCategory.ofExisting k (Center A)

/-- Natale, Theorem 5.6. Any choices of spherical pivots witnessing
S-equivalence of the centers suffice. -/
theorem solvable_of_s_equivalent [BraidedFusionCategory k C] [FusionCategory k D]
    (weak : IsWeaklyGroupTheoreticalFusion k C) (sol : IsSolvableFusion k D)
    (p : PivotalStructure C) (hp : p.IsSpherical)
    (q : PivotalStructure D) (hq : q.IsSpherical)
    (e : SMatrixEquiv k (ribbonCenterOfSpherical k p hp) (ribbonCenterOfSpherical k q hq)) :
    IsSolvableFusion k C := by
  let := SimpleClass.fintype k C
  obtain ⟨H,g,f,j,m⟩ := CrossedBraiding.maximal_embedding k C
  let i : LinearBraidedEmbedding k C (Center C) :=
    { F := Center.ofBraided C, ff := centerOfBraidedFullyFaithful
      additive := ⟨fun {_ _ _ _} => Center.ext _ _ rfl⟩
      linear := ⟨fun _ _ => Center.ext _ _ rfl⟩ }
  let := e.solvable_group (centerRibbon_isModular_over k p hp) sol.center (j.trans i)
  exact Deequivariantization.solvable_of_group j m weak

end CatLib
