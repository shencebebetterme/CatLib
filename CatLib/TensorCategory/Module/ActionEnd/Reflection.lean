/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:26:15 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Order

/-! # Detection of subcategory inclusions by the adjoint algebra -/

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


variable {M}
local notation "B" => SimpleProjectiveCovers.choose k M
local notation "q" => quotient k P
local notation "r" => quotient k Q

/-- A factorization of the end quotients forces a kernel inclusion on
each projective cover. The test functor has projective simple values. -/
theorem kernel_cover (tr : TransitiveAction C M)
    (u : (subcategoryEnd k C P).X ⟶ (subcategoryEnd k C Q).X)
    (e : reduction k C P ≫ u = reduction k C Q) (i : SimpleClass M) :
    kernel.ι ((q).hom.app ((B).obj i)) ≫ (r).hom.app ((B).obj i) = 0 := by
  let K := kernel ((q).hom.app ((B).obj i))
  let ι : K ⟶ (B).obj i := kernel.ι _
  have ex := ModuleWeight.exact k tr
  obtain ⟨X,p,ep⟩ := (ModuleInternalHom.generator_iff_composition_factors k ex i.rep).mpr
    (fun j => tr _ (Simple.not_isZero i.rep) j.rep) K
  obtain ⟨W⟩ := EnoughProjectives.presentation X
  let F := actionLeft M W.p
  obtain ⟨_,_⟩ := actionLeft_exact (M := M) W.p
  let (j : SimpleClass M) : Projective (F.obj j.rep) := ex W.p W.projective _
  let (j : SimpleClass M) : Epi ((B).π j) := ((B).isCover j).epi
  let s (j : SimpleClass M) := Projective.factorThru (𝟙 (F.obj j.rep)) (F.map ((B).π j))
  have hs (j : SimpleClass M) : s j ≫ F.map ((B).π j) = 𝟙 _ := Projective.factorThru_comp _ _
  let a : F.obj i.rep ⟶ K := (actionRight C i.rep).map W.f ≫ p
  let v : ∀ j : SimpleClass M, F.obj j.rep ⟶ (B).obj j :=
    Function.update (fun _ => 0) i (a ≫ ι)
  obtain ⟨g,hg,_⟩ := (B).existsUnique_natTrans k (split_of_isAlgClosed M k) F (𝟭 M) s hs v
  let H := (tau k P).obj
  let : H.Linear k := (tau k P).property.2
  let : H.Additive := rightExactFunctor_le_additiveFunctor M M _ (tau k P).property.1
  have z : g ≫ (q).hom = 0 := by
    apply ((B).existsUnique_natTrans k (split_of_isAlgClosed M k) F H s hs (fun _ => 0)).unique
    · intro j
      change s j ≫ g.app _ ≫ (q).hom.app _ = 0
      erw [← assoc, hg]
      by_cases h : j = i
      · subst j
        rw [show v i = a ≫ ι from Function.update_self .., assoc, kernel.condition, comp_zero]
      · erw [show v j = 0 from Function.update_of_ne h _ _,zero_comp]
    · intro j
      simp
  have z' := test_reduction k C P Q u e g z
  have kill : g.app ((B).obj i) ≫ (r).hom.app ((B).obj i) = 0 :=
    congrArg (fun t => t.app ((B).obj i)) z'
  let : Epi a := epi_comp _ _
  apply (cancel_epi a).mp
  erw [comp_zero, ← assoc, ← show s i ≫ g.app ((B).obj i) = a ≫ ι from
    (hg i).trans (Function.update_self ..), assoc, kill, comp_zero]

omit [IsAlgClosed k] in
private theorem factor_sum {J : Type*} [Fintype J] (V : J → M) {Y : M} (p : ⨁ V ⟶ Y)
    (h : ∀ j, ∃ g : (tau k P).obj.obj (V j) ⟶ Y, (q).hom.app (V j) ≫ g = biproduct.ι V j ≫ p) :
    ∃ g : (tau k P).obj.obj (⨁ V) ⟶ Y, (q).hom.app (⨁ V) ≫ g = p := by
  choose g hg using h
  refine ⟨∑ j, (tau k P).obj.map (biproduct.π V j) ≫ g j, ?_⟩
  rw [Preadditive.comp_sum]
  have eq (j : J) : (q).hom.app (⨁ V) ≫ (tau k P).obj.map (biproduct.π V j) ≫ g j =
      (biproduct.π V j ≫ biproduct.ι V j) ≫ p := by
    erw [← assoc, ← (q).hom.naturality, assoc, hg, assoc]
    rfl
  simp_rw [eq]
  rw [← Preadditive.sum_comp, biproduct.total, id_comp]

/-- Shimizu, Theorem 4.6. Even a factorization in the underlying category
detects inclusion when the action is exact and indecomposable. -/
theorem order_iff (ex : IsExactModuleAction C M) (hi : IsIndecomposableModuleCategory k C M) :
    Q ≤ P ↔ ∃ u : (subcategoryEnd k C P).X ⟶ (subcategoryEnd k C Q).X,
      reduction k C P ≫ u = reduction k C Q := by
  refine ⟨fun h => ⟨(restrictEnd k C P Q h).hom, reduction_fac k C P Q h⟩, ?_⟩
  rintro ⟨u,e⟩ Y hY
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := Fintype.ofFinite (SimpleClass M)
  let G := FiniteAbelianCategory.basicGenerator k M
  let b := Module.finBasis k (G ⟶ Y)
  have epi : Epi (biproduct.desc b) :=
    FiniteRightAdjoint.epi_basisDesc k G Y (FiniteAbelianCategory.basicGenerator_isSeparator k M)
  suffices ∃ g : (tau k P).obj.obj (⨁ fun _ : Fin (Module.finrank k (G ⟶ Y)) => G) ⟶ Y,
      (q).hom.app _ ≫ g = biproduct.desc b by
    obtain ⟨g,hg⟩ := this
    let := epi_of_epi_fac hg
    exact P.prop_of_epi g (tau_mem k P _)
  apply factor_sum
  intro j
  apply factor_sum k P (B).obj
  intro i
  obtain ⟨d,hd⟩ := factors k Q hY (biproduct.ι (B).obj i ≫ biproduct.ι (fun _ => G) j ≫ biproduct.desc b)
  have z := kernel_cover k C P Q (hi.transitive k ex) u e i
  let v := Abelian.epiDesc ((q).hom.app _) ((r).hom.app _) z
  refine ⟨v ≫ d,?_⟩
  erw [← assoc, Abelian.comp_epiDesc,hd]

end CatLib.ActionEnd
