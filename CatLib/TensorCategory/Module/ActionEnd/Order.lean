/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:25:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Idempotent
public import CatLib.TensorCategory.Module.ActionEnd.Projection
public import CatLib.TensorCategory.Module.Dimension.Normalization

/-! # Algebra quotients attached to topologizing subcategories -/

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
variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]

variable (Q : ObjectProperty M) [Q.ContainsZero] [Q.IsClosedUnderSubobjects]
    [Q.IsClosedUnderQuotients] [Q.IsClosedUnderFiniteProducts]


open scoped CategoryTheory.Obj
variable {M}
local notation "R" => right k C M

/-- The end over a subcategory, in the reflector model (4.5). -/
def subcategoryEnd : Mon C := by
  letI := (adj k C M).rightAdjointLaxMonoidal
  exact Mon.mk ((R).obj (tau k P))

/-- The restriction homomorphism from the end over the entire category. -/
def reduction : (R).obj (𝟙_ _) ⟶ (subcategoryEnd k C P).X :=
  (R).map (quotient k P)

omit [IsAlgClosed k] in
theorem reduction_hom :
    letI := (adj k C M).rightAdjointLaxMonoidal
    IsMonHom ((R).map (quotient k P)) := by
  let := (adj k C M).rightAdjointLaxMonoidal
  infer_instance

def restrictEnd (h : Q ≤ P) : subcategoryEnd k C P ⟶ subcategoryEnd k C Q := by
  letI := (adj k C M).rightAdjointLaxMonoidal
  exact Mon.Hom.mk ((R).map (restrict k P Q h))

omit [IsAlgClosed k] in
theorem reduction_fac (h : Q ≤ P) :
    reduction k C P ≫ (restrictEnd k C P Q h).hom = reduction k C Q :=
  ((R).map_comp _ _).symm.trans (congrArg (R).map (restrict_fac k P Q h))

theorem reduction_epi (ex : IsExactModuleAction C M) : Epi (reduction k C P) := by
  let := (ActionEnd.exact k C M ex (adj k C M)).2
  exact (R).map_epi (quotient k P)

/-- Lemma 4.5 and the order preserving part of Theorem 4.6. -/
theorem restrict_epi (ex : IsExactModuleAction C M) (h : Q ≤ P) :
    Epi (restrictEnd k C P Q h).hom := by
  let := reduction_epi k C Q ex
  exact epi_of_epi_fac (reduction_fac k C P Q h)

omit [IsAlgClosed k] in
theorem test_reduction (u : (subcategoryEnd k C P).X ⟶ (subcategoryEnd k C Q).X)
    (e : reduction k C P ≫ u = reduction k C Q) {T : C}
    (g : actionLeft M T ⟶ 𝟭 M) (hg : g ≫ (quotient k P).hom = 0) :
    g ≫ (quotient k Q).hom = 0 := by
  let a := adj k C M
  let f : (action k C M).obj T ⟶ 𝟙_ _ := ObjectProperty.homMk g
  have hf : f ≫ quotient k P = 0 := ObjectProperty.hom_ext _ hg
  have h : f ≫ quotient k Q = 0 := by
    apply (a.homAddEquiv T _).injective
    rw [map_zero]
    change a.homEquiv T _ (f ≫ quotient k Q) = _
    rw [Adjunction.homEquiv_naturality_right, ← show (R).map (quotient k P) ≫ u =
        (R).map (quotient k Q) from e, ← assoc, ← Adjunction.homEquiv_naturality_right, hf]
    change a.homAddEquiv _ _ 0 ≫ u = _
    rw [map_zero,zero_comp]
  exact congrArg (fun x => x.hom) h

end CatLib.ActionEnd
