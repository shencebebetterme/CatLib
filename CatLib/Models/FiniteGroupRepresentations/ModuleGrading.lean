/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:32:18 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ModuleFrame
public import CatLib.Models.FiniteGroupRepresentations.ModuleTranslation

/-! # The grading on the endomorphisms of a function module

The coordinate projections of the regular representation are precisely
the translated actions. The corresponding columns split the free module
into translates, so every endomorphism has a unique sum of homogeneous
components. This is the stabilizer computation in EGNO 7.4.10 and 7.12.20.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations.ModuleFrame
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open scoped MonoidalLeftAction TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u w
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
local notation "A" => Mon.X (functionAlgebra k G)
local notation "T" => leftActionMonad M (A)
variable (S : CatLib.LeftActionModules M (functionAlgebra k G).X) (V : FDRep k G)

local notation "B" => Pi.basisFun k G

omit [Abelian M] [Linear k M] [LinearModuleCategory (FDRep k G) M k] in
theorem regular_row (g : G) :
    row (A) ((B).coord g) = translate k G g ▷ (A) ≫ pointwise k G := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro f h
  funext x
  change (B).repr ((A).ρ x⁻¹ f) g * h x = f (x*g) * h x
  rw [Pi.basisFun_repr]
  change f (x⁻¹⁻¹ * g) * h x = _
  rw [inv_inv]

omit [Abelian M] [Linear k M] [LinearModuleCategory (FDRep k G) M k] in
theorem coord_eq_proj (g : G) : coord S (A) ((B).coord g) = proj S g := by
  let : IsSplitEpi S.a := IsSplitEpi.mk' ⟨(T).η.app S.A, S.unit⟩
  let : Epi ((A) ⊴ₗ S.a) := inferInstanceAs (Epi ((actionLeft M (A)).map S.a))
  apply (cancel_epi ((A) ⊴ₗ S.a)).mp
  unfold proj
  erw [action_coord, regular_row, comp_actionHomLeft, Category.assoc,
    action_exchange_assoc, action_assoc, actionHomLeft_action, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The inclusion of the translated summand of the free module. -/
def inc (g : G) : S.A ⟶ (A) ⊙ₗ S.A := col S (A) (B g)

theorem inc_proj [DecidableEq G] (g h : G) :
    inc S g ≫ proj S h = if g = h then 𝟙 S.A else 0 := by
  rw [inc, ← coord_eq_proj, col_coord]
  change (B).repr (B g) h • 𝟙 _ = _
  by_cases e : g = h <;> simp [e, Ne.symm]

theorem sum_proj_inc : ∑ g, proj S g ≫ inc S g = 𝟙 ((A) ⊙ₗ S.A) := by
  simp_rw [← coord_eq_proj]
  exact sum_coord_col S (A) (B)

theorem proj_ext {Y : M} {f h : Y ⟶ (A) ⊙ₗ S.A}
    (eq : ∀ g, f ≫ proj S g = h ≫ proj S g) : f = h := by
  rw [← Category.comp_id f, ← Category.comp_id h, ← sum_proj_inc,
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, eq, Category.assoc]

/-- Each regular column intertwines the translated and free actions. -/
theorem inc_linear (g : G) :
    proj S g ≫ inc S g = (A) ⊴ₗ inc S g ≫ (αₗ (A) (A) S.A).inv ≫ pointwise k G ⊵ₗ S.A := by
  classical
  apply proj_ext S
  intro h
  simp only [Category.assoc]
  erw [← proj_assoc S h, ← actionHomRight_comp_assoc (A) (inc S g), inc_proj]
  by_cases e : g = h
  · subst h
    simp
  · rw [ite_eq_right e]
    have z : (A) ⊴ₗ (0 : S.A ⟶ S.A) = 0 := (actionLeft M (A)).map_zero _ _
    rw [z, zero_comp, comp_zero]

/-- Extend a morphism freely, then restrict to the indicated summand. -/
def homComponent (R : LeftActionModules M (functionAlgebra k G).X) (g : G) :
    (S.A ⟶ R.A) →ₗ[k] (S.A ⟶ R.A) where
  toFun f := inc S g ≫ (A) ⊴ₗ f ≫ R.a
  map_add' f h := by
    have add : (A) ⊴ₗ (f+h) = (A) ⊴ₗ f + (A) ⊴ₗ h :=
      (actionLeft M (A)).map_add
    rw [add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a f := by
    have sm : (A) ⊴ₗ (a • f) = a • (A) ⊴ₗ f :=
      (actionLeft M (A)).map_smul a f
    rw [sm, Linear.smul_comp, Linear.comp_smul]
    rfl

theorem homComponent_linear (R : LeftActionModules M (functionAlgebra k G).X)
    (g : G) (f : S.A ⟶ R.A) :
    proj S g ≫ homComponent S R g f = (A) ⊴ₗ homComponent S R g f ≫ R.a := by
  change proj S g ≫ inc S g ≫ (A) ⊴ₗ f ≫ R.a =
    (A) ⊴ₗ (inc S g ≫ (A) ⊴ₗ f ≫ R.a) ≫ R.a
  rw [← Category.assoc, inc_linear]
  simp only [Category.assoc, actionHomRight_comp]
  erw [← action_exchange_assoc (pointwise k G) f, tensor_actionHomRight]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc, action_assoc]
  rfl

theorem sum_homComponent (R : LeftActionModules M (functionAlgebra k G).X)
    (f : S.A ⟶ R.A) : ∑ g, homComponent S R g f = f := by
  have eq (g : G) : (T).η.app S.A ≫ proj S g = 𝟙 S.A := by
    change ((λₗ[FDRep k G] S.A).inv ≫ η[(A)] ⊵ₗ S.A) ≫
      translate k G g ⊵ₗ S.A ≫ S.a = _
    rw [Category.assoc, ← comp_actionHomLeft_assoc, IsMonHom.one_hom, ← Category.assoc]
    exact S.unit
  calc
    _ = ∑ g, (T).η.app S.A ≫ (proj S g ≫ inc S g) ≫ (A) ⊴ₗ f ≫ R.a := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Category.assoc, ← Category.assoc, eq]
      erw [Category.id_comp]
      rfl
    _ = f := by
      erw [← Preadditive.comp_sum, ← Preadditive.sum_comp, sum_proj_inc, Category.id_comp]
      have nat : f ≫ (T).η.app R.A = (T).η.app S.A ≫ (A) ⊴ₗ f := (T).η.naturality f
      erw [← Category.assoc, ← nat, Category.assoc, R.unit, Category.comp_id]

/-- Component in degree g of an endomorphism of the carrier. -/
abbrev component (g : G) := homComponent S S g

theorem component_mem (g : G) (f : S.A ⟶ S.A) :
    component S g f ∈ degree S g := homComponent_linear S S g f

theorem component_eq [DecidableEq G] (g h : G) (f : S.A ⟶ S.A) (hf : f ∈ degree S h) :
    component S g f = if g = h then f else 0 := by
  change proj S h ≫ f = (A) ⊴ₗ f ≫ S.a at hf
  change inc S g ≫ (A) ⊴ₗ f ≫ S.a = _
  rw [← hf, ← Category.assoc, inc_proj]
  split <;> simp

theorem sum_component (f : S.A ⟶ S.A) : ∑ g, component S g f = f :=
  sum_homComponent S S f

/-- A nonzero map of carriers gives a nonzero homogeneous component.
For simple modules this identifies one with a translate of the other. -/
theorem exists_translation_iso (R : LeftActionModules M (functionAlgebra k G).X)
    [Simple S] [Simple R] (f : S.A ⟶ R.A) (nf : f ≠ 0) :
    ∃ g : G, Nonempty (((translation k M g).functor.obj S) ≅ R) := by
  obtain ⟨g, ng⟩ : ∃ g, homComponent S R g f ≠ 0 := by
    by_contra! h
    exact nf ((sum_homComponent S R f).symm.trans (Finset.sum_eq_zero fun i _ => h i))
  let := (actionLeft_exact (M := M) (A)).2
  let : Simple ((translation k M g).functor.obj S) := simple_obj _ S
  let p : (translation k M g).functor.obj S ⟶ R :=
    ⟨homComponent S R g f, (homComponent_linear S R g f).symm⟩
  have np : p ≠ 0 := fun e => ng (congrArg (fun t => t.f) e)
  let := isIso_of_hom_simple np
  exact ⟨g, ⟨asIso p⟩⟩

theorem degree_independent : iSupIndep (degree S) := by
  classical
  intro g
  apply Submodule.disjoint_def.mpr
  intro f hf other
  have le : (⨆ h, ⨆ (_ : h ≠ g), degree S h) ≤ LinearMap.ker (component S g) := by
    refine iSup_le fun h => iSup_le fun e x hx => LinearMap.mem_ker.mpr ?_
    rw [component_eq S g h x hx, ite_eq_right (Ne.symm e)]
  exact (ite_eq_left rfl).symm.trans ((component_eq S g g f hf).symm.trans
    (LinearMap.mem_ker.mp (le other)))

theorem degree_spans : ⨆ g, degree S g = ⊤ := by
  apply top_unique
  intro f _
  rw [← sum_component S f]
  exact Submodule.sum_mem _ fun g _ => (le_iSup (degree S) g) (component_mem S g f)

/-- The homogeneous basis elements act on the frame by the original
representation. The group acts by right translation on functions. -/
theorem col_covariance (g : G) (f : S.A ⟶ S.A) (hf : f ∈ degree S g) (v : V) :
    f ≫ col S V v = col S V (V.ρ g v) ≫ V ⊴ₗ f := by
  rw [mem_degree_iff, proj, Category.assoc] at hf
  have un : (T).η.app S.A ≫ translate k G g ⊵ₗ S.A = (T).η.app S.A := by
    change ((λₗ[FDRep k G] S.A).inv ≫ η[(A)] ⊵ₗ S.A) ≫ _ = _
    rw [Category.assoc, ← comp_actionHomLeft, IsMonHom.one_hom]
    rfl
  have nat : f ≫ (T).η.app S.A = (T).η.app S.A ≫ (A) ⊴ₗ f := (T).η.naturality f
  change f ≫ (T).η.app S.A ≫ column V v ⊵ₗ S.A ≫ (αₗ V (A) S.A).hom ≫ V ⊴ₗ S.a =
    ((T).η.app S.A ≫ column V (V.ρ g v) ⊵ₗ S.A ≫ (αₗ V (A) S.A).hom ≫ V ⊴ₗ S.a) ≫ V ⊴ₗ f
  rw [← Category.assoc, nat, Category.assoc, action_exchange_assoc, tensor_actionHomRight]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc, ← actionHomRight_comp V ((A) ⊴ₗ f), ← hf,
    actionHomRight_comp V (translate k G g ⊵ₗ S.A), actionHomRight_comp V S.a]
  have tr := congrArg (fun p => p ⊵ₗ S.A) (column_translate V g v)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft] at tr
  have tr' := congrArg (fun p => (T).η.app S.A ≫ p ≫ (αₗ V (A) S.A).hom) tr
  simp only [Category.assoc] at tr'
  erw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc ((T).η.app S.A) (translate k G g ⊵ₗ S.A), un] at tr'
  exact (reassoc_of% tr') _

end CatLib.FiniteGroupRepresentations.ModuleFrame
