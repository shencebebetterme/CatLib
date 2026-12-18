/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:34:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.FirstLayer

/-! # The first layer is spanned by irreducible characters -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v

variable (k : Type*) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M] [IsAlgClosed k]

variable {M}
local notation "U" => first M k
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    {S : M ⥤ M} (s : ∀ m n, (H m n)ᘁ ≅ H n (S.obj m))
    (ex : IsExactModuleAction C M)

/-- Equation (6.17) followed by relative Serre duality. -/
def firstEquiv [Fintype (SimpleClass M)] :
    layer k C U ≃ₗ[k] (∀ i : SimpleClass M, i.rep ⟶ S.obj i.rep) := by
  let := reduction_epi k C U ex
  let := coordinates_iso k C h ex
  let a := Linear.leftComp k (𝟙_ C) (reduction k C U)
  let e := LinearEquiv.ofInjective a (fun _ _ z => (cancel_epi (reduction k C U)).mp z)
  exact e.symm.trans <| (Linear.homCongr k (asIso (coordinates k C h)) (Iso.refl _)).trans <|
    (biproductHomLinearEquiv k (fun i : SimpleClass M => H i.rep i.rep) _).trans
      (LinearEquiv.piCongrRight (fun i => (serreDuality h s i.rep i.rep).symm))

variable (j : 𝟭 M ≅ S) (t : InternalTrace k C M)
include h s j ex in
/-- Section 6.5. Irreducible characters span the first layer. -/
theorem first_span :
    Submodule.span k (Set.range fun i : SimpleClass M => t.character i.rep) = layer k C U := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨component k U C h (head k i) ≫ t.tr i.rep (H i.rep i.rep) (h i.rep i.rep).eval,?_⟩
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ t.tr i.rep (H i.rep i.rep) (h i.rep i.rep).eval)
      (reduction_component k U C h (head k i))).trans (t.eq_projection h i.rep).symm)
  · rw [finrank_span_eq_card (t.independent ex (split_of_isAlgClosed M k)),
      (firstEquiv k C h s ex).finrank_eq, Module.finrank_pi_fintype]
    have eq (i : SimpleClass M) : Module.finrank k (i.rep ⟶ S.obj i.rep) = 1 :=
      (Linear.homCongr k (Iso.refl i.rep) (j.symm.app i.rep)).finrank_eq.trans
        (finrank_endomorphism_simple_eq_one k _)
    simp [eq]

omit [IsAlgClosed k] in
theorem layer_top (ss : ∀ X : M, IsFiniteSemisimple X) : layer k C U = ⊤ := by
  let a := (rightExactLinear k M M).ι.map (quotient k U)
  let (X : M) : IsIso (a.app X) := quotient_iso k U (ss X)
  let : IsIso a := NatIso.isIso_of_isIso_app a
  let := isIso_of_reflects_iso (quotient k U) (rightExactLinear k M M).ι
  let : IsIso (reduction k C U) := (right k C M).map_isIso (quotient k U)
  apply LinearMap.range_eq_top.mpr
  exact fun f => ⟨inv (reduction k C U) ≫ f,IsIso.hom_inv_id_assoc _ _⟩

end CatLib.ActionEnd
