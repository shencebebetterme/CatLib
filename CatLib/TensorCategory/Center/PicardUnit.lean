/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:54:30 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardProduct
public import CatLib.TensorCategory.Module.RegularCentralComparison

/-! # The regular Picard class for arbitrary object universes

A Picard module uses the maximum of the object and morphism universes.
Even when the original category has a smaller object universe, the identity
class is represented by a module equivalent to the regular module.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory BraidedAutEquivClass MonoidallyIsomorphic
attribute [local instance]
  regularLinearModuleCategory actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] [BraidedCategory C]
local notation "R" => regularMoritaDualEquivalence k C
local notation "O" => CenterOpposite.functor C

/-- Every module in the identity class is equivalent to C, with its
positive right translations identified with the ordinary regular action. -/
theorem regular_of_class_eq_one (M : PicardModule k C) (h : M.cls = 1) :
    Nonempty (BimoduleCategoryEquivalence C C M.morita.carrier C) := by
  have h₁ := congrArg (PicardClasses.inclusion k C) h
  rw [cls, PicardClasses.inclusion_mk, map_one] at h₁
  have h₂ : (of M.morita.transport)⁻¹ = 1 := by
    rw [← MoritaClasses.brauerPicard_mk, h₁, map_one]
  have p : MonoidallyIsomorphic M.morita.transport.equiv.functor (𝟭 (Center C)) :=
    (of_eq_iff (F := M.morita.transport) (G := LinearBraidedEquivalence.refl)).mp
      (inv_eq_one.mp h₂)
  have q : MonoidallyIsomorphic (M.morita.transport.equiv.functor ⋙ O) (O) :=
    (p.whiskerRight (O)).trans
      ⟨(O).leftUnitor, inferInstanceAs (NatTrans.IsMonoidal (O).leftUnitor.hom)⟩
  have a := M.morita.dual.selected_comparison.trans
    (q.whiskerRight (FusionCenter.mapEquivalence M.morita.dual.equiv.functor))
  obtain ⟨d⟩ := (MoritaModule.regularDual_iff k C (fun [_] [_] =>
    Nonempty (CentralTranslationComparison C (O)))).mpr ⟨CentralTranslationComparison.regular C⟩
  apply (MoritaModule.regularDual_iff k C (fun [_] [_] =>
    Nonempty (BimoduleCategoryEquivalence C C M.morita.carrier C))).mp
  exact CentralEnd.equivalent_of_center M.morita.dual (R) M.exactAction
    (fun P _ X => projective_tensor_right P X) (O) a ((R).comparison_of_translation d)

variable (k C)

/-- A representative valid even when C itself lives below its morphisms. -/
def regularRepresentative : PicardModule k C :=
  Quotient.out (1 : PicardClasses k C)

@[simp] theorem regularRepresentative_class : (regularRepresentative k C).cls = 1 :=
  Quotient.out_eq (1 : PicardClasses k C)

/-- The regular representative has C as its underlying module up to equivalence. -/
def regularRepresentative_equivalence :
    BimoduleCategoryEquivalence C C (regularRepresentative k C).morita.carrier C :=
  (regular_of_class_eq_one _ (regularRepresentative_class k C)).some

end CatLib.PicardModule
