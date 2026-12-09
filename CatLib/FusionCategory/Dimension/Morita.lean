module

public import CatLib.FusionCategory.Dimension.AlgebraModuleDual
public import CatLib.FusionCategory.Dimension.ReverseTensor

/-! # FP dimensions from categorical Morita data

A Morita comparison identifies the reverse tensor of `D` with the
equivariant endofunctors of a `C`-module category. Evaluation and free
bimodule induction compute the dimension of this dual for a semisimple
algebra-module presentation. See EGNO, *Tensor Categories*, §7.16.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k]
section Linear
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [Abelian C] [Abelian D] [Abelian M] [Linear k C] [Linear k D] [Linear k M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
  (e : MoritaDualEquivalence (C := C) (D := D) k M)

/-- The comparison is additive on transformations, computed componentwise. -/
instance comparisonAdditive : e.equiv.functor.Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    have w := e.linear 1 f.unmop g.unmop m
    simp only [one_smul] at w
    exact w

/-- The scalar equality on components makes the entire comparison `k`-linear. -/
instance comparisonLinear : e.equiv.functor.Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    have w := e.linear r f.unmop 0 m
    rw [add_zero] at w
    change _ = _ + (e.equiv.functor.map (0 : X ⟶ Y)).unmop.hom.hom.app m at w
    rw [e.equiv.functor.map_zero] at w
    exact w.trans (add_zero _)

end Linear

section Algebra
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  [IsAlgClosed k] {A : Mon C} [Nonempty (SimpleClass (RightModules A.X))]
  (e : MoritaDualEquivalence (C := C) (D := D) k (RightModules A.X))

include e in
/-- A Morita comparison over an indecomposable semisimple `C_A` gives
`FPdim(C) = FPdim(D)` over every algebraically closed field. -/
theorem globalFPDim_of_algebraModules (ss : ∀ m : RightModules A.X, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X)) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let := FusionCategory.reverseTensor (k := k) (C := D)
  exact (DualModuleCategory.globalFPDim_of_algebraPresentation k A e.equiv ss irr).symm.trans
    (fusionGlobalFPDim_reverse k)
end Algebra
end CatLib.MoritaDualEquivalence
