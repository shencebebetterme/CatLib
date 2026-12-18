/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:20:33 +08:00
-/
module

public import CatLib.FusionCategory.OddSquarefree.Transparent
public import CatLib.FusionCategory.SuperWitt.CenterTransfer
public import CatLib.FusionCategory.Witt.LocalPositivity

/-! # A transparent Tannakian reduction outside the two small centers -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FiniteGroupRepresentations
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
universe u v
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]

theorem transparent_group (nd : ¬ IsMugerNondegenerate C) (ns : ¬ IsSlightlyDegenerate ℂ C) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), 1 < Nat.card G ∧
      ∃ (F : FDRep ℂ G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
        (_ : F.Full) (_ : F.Faithful), ∀ V X, Centralizes X (F.obj V) := by
  let := SimpleClass.fintype ℂ C
  let Z := (⊤ : ClosedSimpleClasses ℂ C).centralizer
  have large : 1 < Z.fpDim := by
    have ne : Z ≠ ClosedSimpleClasses.trivial ℂ :=
      mt (isMugerNondegenerate_iff_centralizer_top ℂ).mpr nd
    simpa only [fpDim_trivial] using strictMono_fpDim (lt_of_le_of_ne Z.trivial_le ne.symm)
  let := Z.symmetryOfTransparent le_rfl
  let := SimpleClass.fintype ℂ Z.Category
  let := SymmetricFusionCategory.ofExisting ℂ Z.Category
  let := BraidedFusionCategory.ofExisting ℂ Z.Category
  have ex : HasNontrivialTannakianSubcategory ℂ Z.Category := by
    by_cases big : 2 < Z.fpDim
    · exact exists_nontrivial_tannakian_of_symmetric big
    obtain ⟨m,hm⟩ := (integral_of_symmetric_over (C := Z.Category) ℂ).isWeaklyIntegral ℂ
    change Z.fpDim = (m : ℝ) at hm
    have hi : 1 < m := by exact_mod_cast (large.trans_eq hm)
    have lo : m ≤ 2 := by exact_mod_cast hm.ge.trans (le_of_not_gt big)
    have two : Z.fpDim = 2 := by rw [hm,show m = 2 by omega];norm_num
    rcases tannakian_or_sVec_of_two ℂ (C := Z.Category) two with tan | sup
    · exact ⟨Z.Category,inferInstance,inferInstance,tan,large,
        ⟨{ F := 𝟭 _, ff := Functor.FullyFaithful.id _ }⟩⟩
    exfalso
    apply ns
    let G := sup.some.symm
    let F := G.equiv.functor ⋙ Z.property.ι
    have eq (W : C) : Z.property W ↔ ∀ V, Centralizes W V := by
      unfold Z
      rw [centralizer,centralizerClasses_property,property_top]
      exact ⟨fun h X => h X True.intro,fun h X _ => h X⟩
    refine ⟨{ F := F
              ff := G.equiv.fullyFaithfulFunctor.comp Z.property.fullyFaithfulι
              transparent := fun W => ?_ }⟩
    rw [← eq]
    constructor
    · rintro ⟨X,⟨a⟩⟩
      exact Z.property.prop_of_iso a (G.equiv.functor.obj X).property
    · intro h
      let X : Z.Category := ⟨W,h⟩
      exact ⟨G.equiv.inverse.obj X,⟨Z.property.ι.mapIso (G.equiv.counitIso.app X)⟩⟩
  obtain ⟨D,dc,ds,tan,gt,⟨j⟩⟩ := ex
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep ℂ D).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ G
  rw [fusionGlobalFPDim_equivalence ℂ E.equiv,FiniteGroupRepresentations.globalFPDim] at gt
  let := j.ff.full
  let := j.ff.faithful
  let F := E.symm.equiv.functor ⋙ j.F ⋙ Z.property.ι
  refine ⟨G,group,inferInstance,by exact_mod_cast gt,
    F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro V X
  have h := (j.F.obj (E.symm.equiv.functor.obj V)).property
  change (⊤ : ClosedSimpleClasses ℂ C).centralizer.property (F.obj V) at h
  rw [centralizer,centralizerClasses_property,property_top] at h
  exact (h X True.intro).symm

open Deequivariantization

theorem reduce_center (pu : IsPseudoUnitary C) (nd : ¬ IsMugerNondegenerate C)
    (ns : ¬ IsSlightlyDegenerate ℂ C) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : BraidedFusionCategory ℂ D),
      IsPseudoUnitary D ∧ ∃ m : ℕ, 1 < m ∧
        fusionGlobalFPDim (C := C) ℂ = fusionGlobalFPDim (C := D) ℂ * m := by
  obtain ⟨G,g,f,gt,F,br,add,lin,full,faith,central⟩ := transparent_group nd ns
  let A := (algebra F).X
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  let := LocalModules.braidedFusion ℂ A et
  let := (LocalModules.braidedFusion ℂ A et).rigid
  refine ⟨LocalModules A,inferInstance,inferInstance,LocalModules.pseudoUnitary A et pu,
    Nat.card G,gt,?_⟩
  let L := (IsLocalModule A).ι
  let : L.EssSurj := ⟨fun M => ⟨⟨M,isLocalModule_of_centralizes M
    (central (functionAlgebra ℂ G).X _)⟩,⟨Iso.refl _⟩⟩⟩
  let : L.IsEquivalence := {}
  let : L.asEquivalence.functor.Monoidal := inferInstanceAs L.Monoidal
  let : L.asEquivalence.functor.Additive := inferInstanceAs L.Additive
  let : L.asEquivalence.functor.Linear ℂ := inferInstanceAs (L.Linear ℂ)
  have h := fusionGlobalFPDim_equivalence ℂ L.asEquivalence
  have d : fusionFPDim ℂ A = Nat.card G := by
    let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    let := symmetricFusionStructure ℂ G
    let b : Module.Basis G ℂ (functions ℂ G) := Pi.basisFun ℂ G
    change fusionFPDim ℂ (F.obj (functions ℂ G)) = _
    rw [fusionFPDim_map ℂ F (fun V W => (Functor.Monoidal.μIso F V W).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b]
  rw [h, RightModules.globalFPDim ℂ A et,d,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end CatLib.Signature
