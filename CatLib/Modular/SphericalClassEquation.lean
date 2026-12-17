/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:13:46 +08:00
-/
module

public import CatLib.Modular.RibbonDivisibility
public import CatLib.Modular.AlgebraicGaussSums

/-! # The class equation of a spherical fusion category (EGNO 9.3.7)

Compute the dimension of the induced unit using the two descriptions of
induction. The multiplicity is the dimension of Hom(𝟙, F Z), and the
divisibility statement holds even for central simples with multiplicity zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical)

local notation "D" => ∑ i : SimpleClass C, pivotalDimension k p (SimpleClass.rep i) ^ 2
local notation "Z" => SimpleClass (Center C)

include hs

/-- The identity contribution to the class equation is exactly one. -/
theorem sphericalClassEquation :
    letI := fusionCategory_center k C
    D = 1 + ∑ b ∈ Finset.univ.erase (fusionUnitClass (C := Center C) k),
      (Module.finrank k (𝟙_ C ⟶ b.rep.1) : k) * pivotalDimension k p b.rep.1 := by
  let := fusionCategory_center k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let z := ribbonCenterOfSpherical k p hs
  let I := (inductionAdjunction (C := C) k).1
  let u := fusionUnitClass (C := Center C) k
  let m (b : Z) := (Module.finrank k (𝟙_ C ⟶ b.rep.1) : k) * pivotalDimension k p b.rep.1
  have base : pivotalDimension k p (I.obj (𝟙_ C)).1 = D := by
    change pivotalDimension k p (inductionEnd (𝟙_ C)) = _
    unfold inductionEnd
    rw [pivotalDimension_biproduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have dual : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm
    simp only [pivotalDimension_tensor, pivotalDimension_unit_over, dual, mul_one, sq]
  have comparison (A : Center C) :
      pivotalDimension k z.toBraidingTwist.toPivotal A = pivotalDimension k p A.1 := by
    rw [← ribbonTrace_id_eq_pivotalDimension]
    exact centerDimension_eq_pivotalDimension_over k p z (centerBraidingTwist_induced p) A
  have total : D = ∑ b, m b := by
    rw [← base, ← comparison, pivotalDimension_sum_simples]
    refine Finset.sum_congr rfl fun b _ => ?_
    have mult : Module.finrank k (b.rep ⟶ I.obj (𝟙_ C)) =
        Module.finrank k (𝟙_ C ⟶ b.rep.1) :=
      (adjointHomLinearEquiv k (inductionAdjunction k).2 b.rep (𝟙_ C)).finrank_eq.trans
        (simple_hom_finrank_swap k (𝟙_ C) b.rep.1).symm
    rw [mult, comparison]
  have vacuum : m u = 1 := by
    let e : u.rep.1 ≅ 𝟙_ C := (Center.forget C).mapIso (SimpleClass.repOfIso (𝟙_ (Center C)))
    have dim : pivotalDimension k p u.rep.1 = pivotalDimension k p (𝟙_ C) :=
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (pivotalDimension_iso p e)
    dsimp only [m]
    rw [(Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq, dim, pivotalDimension_unit_over,
      finrank_hom_simple_simple k, ite_eq_left ⟨Iso.refl _⟩, Nat.cast_one, mul_one]
  rw [total, ← Finset.add_sum_erase _ m (Finset.mem_univ u), vacuum]

end CatLib.FusionCenter
