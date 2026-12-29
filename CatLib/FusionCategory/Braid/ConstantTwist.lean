/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:09 +08:00
-/
module

public import CatLib.FusionCategory.ProjectiveCentralizer
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.Modular.MugerNondegeneracy

/-! # Projective centralization from a constant channel twist

When all simple constituents of a tensor product have the same twist,
the double braiding is scalar. In particular the first factor centralizes
every constituent of the adjoint product of the second.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {x y : SimpleClass C}

theorem hasScalarDoubleBraiding_of_constant_twist (r : BraidingTwist C) (t : kˣ)
    (h : ∀ z : SimpleClass C, fusionMultiplicity k x.rep y.rep z.rep ≠ 0 →
      Vafa.Balanced.twistUnit k r z = t) :
    HasScalarDoubleBraiding k x.rep y.rep := by
  refine ⟨t / (Vafa.Balanced.twistUnit k r x * Vafa.Balanced.twistUnit k r y), ?_⟩
  apply hom_ext_from_simple k
  intro z f
  by_cases zero : f = 0
  · simp [zero]
  have occ : fusionMultiplicity k x.rep y.rep z.rep ≠ 0 :=
    Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, zero⟩)
  rw [Vafa.Balanced.doubleBraiding_channel k r f, SimpleClass.of_rep, SimpleClass.of_rep,
    SimpleClass.of_rep, h z occ, Linear.comp_smul, Category.comp_id]

theorem centralizes_adjoint_entry {z : SimpleClass C}
    (h : HasScalarDoubleBraiding k x.rep y.rep)
    (occ : fusionMultiplicity k y.rep (fusionDualClass k y).rep z.rep ≠ 0) :
    Centralizes x.rep z.rep := by
  let := SimpleClass.fintype k C
  have t : ∃ f : z.rep ⟶ y.rep ⊗ (fusionDualClass k y).rep, f ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero occ)
  obtain ⟨f,nz⟩ := (fusion_coeff_dual_ne_zero_iff k y z).mp
    ((fusion_coeff_ne_zero_iff k y (fusionDualClass k y) z).mpr t)
  let := mono_of_nonzero_from_simple nz
  let := (tensorLeftAdjunction x.rep (x.repᘁ : C)).isRightAdjoint
  let : Mono (x.rep ◁ f) := (tensorLeft x.rep).map_mono f
  exact ((hasScalarDoubleBraiding_iff_centralizes_tensor_dual x.rep y.rep).mp h).of_mono_right f

/-- One transparent simple with full adjoint support forces symmetry. -/
theorem symmetric_of_transparent_full_adjoint
    (h : ∀ y : SimpleClass C, Centralizes x.rep y.rep)
    (all : ∀ z : SimpleClass C, fusionMultiplicity k x.rep (fusionDualClass k x).rep z.rep ≠ 0) :
    ∀ X Y : C, Centralizes X Y := by
  intro X Y
  refine (transparent_iff_simple k X).mpr ?_ Y trivial
  intro y
  apply Centralizes.symm
  refine (transparent_iff_simple k y.rep).mpr ?_ X trivial
  have hx : HasScalarDoubleBraiding k y.rep x.rep :=
    ⟨1, by rw [Units.val_one, one_smul]; exact (h y).symm⟩
  exact fun z => centralizes_adjoint_entry hx (all z)

end CatLib
