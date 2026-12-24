/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:28:00 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Channels
public import CatLib.FusionCategory.LongoRehren.Pairs

/-! # The canonical element of a multiplicity space

For a simple source `S`, sum `v ⊠ v̅` over an orthonormal basis of
`S ⟶ X`. More generally a tight frame gives a scalar multiple of this
element. The assertion includes rectangular changes of frame.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {S T X Y : C} [Simple S] {J : Type*} [Fintype J]

def kernel (S X : C) [Simple S] : line S ⟶ line X := ∑ a, paired (vertex S X a)

theorem paired_expand (v : S ⟶ X) :
    paired v = ∑ a, box (vertex S X a ≫ dagger v ≫ v) (vertex S X a) := by
  unfold paired
  conv_lhs => arg 2; rw [← vertex_expand v]
  rw [box_sum_right]
  exact sum_congr rfl fun a _ => by
    rw [box_smul_right,coeff_star,← box_smul,← assoc,← restore,Linear.smul_comp,id_comp]

theorem weighted_kernel (f : J → (S ⟶ X)) (w : J → ℂ) (c : ℂ)
    (h : ∀ v : S ⟶ X, ∑ j, w j • (v ≫ dagger (f j) ≫ f j) = c • v) :
    ∑ j, w j • paired (f j) = c • kernel S X := by
  simp only [paired_expand,smul_sum]
  rw [sum_comm,kernel,smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [← box_smul,← box_sum,h,paired]

theorem tight_kernel (f : J → (S ⟶ X)) (c : ℂ)
    (h : ∀ v : S ⟶ X, ∑ j, v ≫ dagger (f j) ≫ f j = c • v) :
    ∑ j, paired (f j) = c • kernel S X := by
  simpa only [one_smul] using weighted_kernel f (fun _ => 1) c (by simpa using h)

theorem kernel_of_unitary (e : S ≅ X) (h : IsUnitaryIso e) :
    kernel S X = paired e.hom := by
  have k := tight_kernel (fun _ : Unit => e.hom) 1
    (fun v => by rw [show dagger e.hom = _ from h]; simp)
  simpa using k.symm

theorem kernel_of_disjoint [Simple T] (h : ¬Nonempty (S ≅ T)) : kernel S T = 0 := by
  refine sum_eq_zero fun a _ => ?_
  let := isIso_of_hom_simple (vertex_ne_zero a)
  exact (h ⟨asIso (vertex S T a)⟩).elim

theorem kernel_transport (S : C) [Simple S] (e : X ≅ Y) (h : IsUnitaryIso e) :
    kernel S X ≫ paired e.hom = kernel S Y := by
  rw [kernel,Preadditive.sum_comp]
  simp only [paired_comp]
  refine (tight_kernel _ 1 ?_).trans (one_smul _ _)
  intro v
  simp only [DaggerCategory.dagger_comp,show dagger e.hom = _ from h,one_smul]
  have k := congrArg (· ≫ e.hom) (resolve (v ≫ e.inv))
  simpa only [Preadditive.sum_comp,assoc,e.inv_hom_id,comp_id] using k

theorem kernel_resolution (S : C) [Simple S] {Z : J → C} (v : ∀ j, Z j ⟶ X)
    (h : ∑ j, dagger (v j) ≫ v j = 𝟙 X) :
    ∑ j, kernel S (Z j) ≫ paired (v j) = kernel S X := by
  simp only [kernel,Preadditive.sum_comp,paired_comp]
  rw [← Fintype.sum_sigma (fun a : Σ j, mult S (Z j) => paired (vertex S (Z a.1) a.2 ≫ v a.1))]
  refine (tight_kernel (fun ja : Σ j, mult S (Z j) => vertex S (Z ja.1) ja.2 ≫ v ja.1) 1
    ?_).trans (one_smul _ _)
  intro f
  rw [Fintype.sum_sigma,one_smul]
  have a (j : J) : ∑ i, f ≫ dagger (vertex S (Z j) i ≫ v j) ≫ vertex S (Z j) i ≫ v j =
      f ≫ dagger (v j) ≫ v j := by
    have k := congrArg (· ≫ v j) (resolve (f ≫ dagger (v j)))
    simpa only [DaggerCategory.dagger_comp,Preadditive.sum_comp,assoc] using k
  simp only [a,← Preadditive.comp_sum,h,comp_id]

theorem kernel_dagger (S X : C) [Simple S] :
    dagger (kernel S X) = ∑ a, paired (dagger (vertex S X a)) :=
  map_sum (daggerMap (line S) (line X)) (fun a => paired (vertex S X a)) univ

theorem kernel_mass (S X : C) [Simple S] :
    kernel S X ≫ dagger (kernel S X) =
      (Module.finrank ℂ (S ⟶ X) : ℂ) • 𝟙 (line S) := by
  rw [kernel_dagger,kernel,Preadditive.sum_comp]
  have e (a : mult S X) :
      paired (vertex S X a) ≫ ∑ b, paired (dagger (vertex S X b)) = 𝟙 (line S) := by
    rw [Preadditive.comp_sum,Fintype.sum_eq_single a,paired_comp,vertex_self,paired_id]
    exact fun b n => by rw [paired_comp,vertex_pair,ite_eq_right n.symm,paired_zero]
  simp only [e,sum_const,card_univ,mult,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end CatLib.LongoRehren
