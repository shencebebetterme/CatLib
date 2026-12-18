/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:57:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MaximalTannakian
public import CatLib.TensorCategory.Tannaka.RepresentationGroup
public import CatLib.Models.FiniteGroupRepresentations.Fusion

/-! # Fusion subcategories of the representations of a simple group -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]

omit [CharZero k] [IsAlgClosed k] [Fintype G] in
theorem trivial_iso [Simple (𝟙_ (FDRep k G))] (V : FDRep k G) [Simple V]
    (h : ∀ g, Action.ρ V g = 1) : Nonempty (𝟙_ (FDRep k G) ≅ V) := by
  have : Nontrivial V := by
    by_contra! hs
    apply id_nonzero V
    ext x
    exact Subsingleton.elim _ _
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let f : 𝟙_ (FDRep k G) ⟶ V :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom ((LinearMap.id : k →ₗ[k] k).smulRight v))
      comm g := by rw [h]; exact (Category.id_comp _).trans (Category.comp_id _).symm }
  have ne : f ≠ 0 := by
    intro z
    have eq := congrArg (fun t : 𝟙_ (FDRep k G) ⟶ V => t.hom.hom.hom (1 : k)) z
    exact hv (by simpa using (show (1 : k) • v = 0 from eq))
  let := (isIso_iff_nonzero f).mpr ne
  exact ⟨asIso f⟩

variable [NeZero (Nat.card G : k)] [IsSimpleGroup G]
theorem simple_subcategories [Fintype (SimpleClass (FDRep k G))]
    (S : ClosedSimpleClasses k (FDRep k G)) : S = ⊥ ∨ S = ⊤ := by
  let J := S.property.ι
  let F := underlying J
  let φ : G →* TensorAut F :=
    { toFun := actionAut J
      map_one' := TensorAut.ext fun X =>
        congrArg (fun a => a.asHom.hom) (map_one (Action.ρ (J.obj X)))
      map_mul' := fun g h => TensorAut.ext fun X =>
        congrArg (fun a => a.asHom.hom) (map_mul (Action.ρ (J.obj X)) g h) }
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with zero | all
  · right
    let (X : S.Category) : Projective X :=
      projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
    have ex := exact_of_all_projective F
    have fiber : IsFiberFunctor k F := ⟨inferInstance,inferInstance,ex.1,ex.2,
      fun X => inferInstanceAs (FiniteDimensional k (J.obj X))⟩
    obtain ⟨H,g,fin,⟨e⟩,E,_⟩ := Tannaka.reconstruct fiber
      (IsMultifusionCategory.semisimple (k := k))
    have le := Nat.card_le_card_of_injective (e.symm ∘ φ)
      (e.symm.injective.comp ((MonoidHom.ker_eq_bot_iff _).mp zero))
    let : NeZero (Nat.card H : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    by_contra ne
    have lt := strictMono_fpDim (lt_top_iff_ne_top.mpr ne)
    rw [fpDim_top,globalFPDim,fpDim,fusionGlobalFPDim_equivalence k E.equiv,globalFPDim] at lt
    exact (not_lt_of_ge le) (by exact_mod_cast lt)
  · left
    apply le_bot_iff.mp
    intro i hi
    let X : S.Category := ⟨i.rep,(simpleSupport.rep_iff _ i).mpr hi⟩
    have triv (g : G) : Action.ρ i.rep g = 1 := by
      have a : φ g = 1 := MonoidHom.mem_ker.mp (by rw [all]; trivial)
      apply End.ext
      apply InducedCategory.hom_ext
      exact congrArg (fun z : TensorAut F => z.asIso.hom.hom.app X) a
    let := FusionCategory.simpleUnit (C := FDRep k G) k
    obtain ⟨e⟩ := trivial_iso i.rep triv
    exact (simpleSupport.rep_iff _ i).mp
      ((⊥ : ClosedSimpleClasses k (FDRep k G)).property.prop_of_iso e (ObjectProperty.prop_unit _))

end CatLib.FusionSeries
