/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:47:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneEvaluation
public import CatLib.CategoryTheory.Abelian.DeligneGenerators

/-! # Extension from balanced pairs by a projective generator -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace BalancedBifunctor
open scoped MonoidalRightAction CategoryTheory.Prod
open RightExactBilinearFunctor
universe u v
variable {k : Type*} [Field k] {C M N P D : Type*}
    [Category* C] [Category.{v} M] [Category.{v} N] [Category.{v} P] [Category.{v} D]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [Abelian M] [Abelian N] [Abelian P] [Abelian D]
    [Linear k M] [Linear k N] [Linear k P] [Linear k D]
    {R : RightExactBalancedFunctor C M N P k} {H : RightExactBalancedFunctor C M N D k}

abbrev bilinear (H : RightExactBalancedFunctor C M N D k) :
    RightExactBilinearFunctor k M N D := ⟨H.obj.toFunctor,H.property⟩

namespace PairMaps

variable (w : PairMaps k R.obj H.obj) (a : M × N)

/-- Action of the endomorphisms of a generating pair on its desired value. -/
def coefficient : LinearEndAction k (R.obj.toFunctor.obj a) (H.obj.toFunctor.obj a) where
  map := w.map a a
  map_id := by rw [← R.obj.toFunctor.map_id,w.map_pure,H.obj.toFunctor.map_id]
  map_comp := w.map_comp

variable [LocallyFinite k P]

local notation "ρ" => coefficient (R := R) (H := H) w a

theorem desc_exists (x : M × N) :
    ∃! f : (ρ).tensorFunctor.obj (R.obj.toFunctor.obj x) ⟶ H.obj.toFunctor.obj x,
      ∀ g, ((ρ).tensor _).pair g ≫ f = w.map a x g :=
  ((ρ).tensor _).universal (w.map a x).toAddMonoidHom (fun b g => w.map_comp b g)

def desc (x : M × N) : (ρ).tensorFunctor.obj (R.obj.toFunctor.obj x) ⟶ H.obj.toFunctor.obj x :=
  (desc_exists (R := R) (H := H) w a x).choose

local notation "δ" => desc (R := R) (H := H) w a

theorem natural {x y : M × N} (f : R.obj.toFunctor.obj x ⟶ R.obj.toFunctor.obj y) :
    (ρ).tensorFunctor.map f ≫ (δ) y = (δ) x ≫ w.map x y f := by
  apply (ρ).hom_ext
  intro g
  have h (z : M × N) (u : R.obj.toFunctor.obj a ⟶ R.obj.toFunctor.obj z) :
      ((ρ).tensor _).pair u ≫ (δ) z = w.map a z u :=
    (desc_exists (R := R) (H := H) w a z).choose_spec.1 u
  change _ ≫ (ρ).tensorMap f ≫ _ = _
  rw [LinearEndAction.pair_tensorMap_assoc,h,← Category.assoc,h,w.map_comp]

theorem coefficient_desc : (ρ).coefficientIso.hom ≫ (δ) a = 𝟙 _ :=
  ((desc_exists (R := R) (H := H) w a a).choose_spec.1 (𝟙 _)).trans (ρ).map_id

def transformation : R.obj.toFunctor ⋙ (ρ).tensorFunctor ⟶ H.obj.toFunctor where
  app := δ
  naturality x y f := by
    change (ρ).tensorFunctor.map _ ≫ _ = _
    rw [natural (R := R) (H := H) w a,w.map_pure]

variable {p : M} {q : N} [Projective p] [Projective q] [Projective (R.obj.toFunctor.obj (p,q))]
    (gp : GeneratesByFiniteSums p) (gq : GeneratesByFiniteSums q)

include w gp gq in
theorem lift : ∃ F : RightExactLinearFunctor k P D, Nonempty (R.obj.postcompose F.obj ≅ H.obj) := by
  let r := coefficient (R := R) (H := H) w (p,q)
  let F : RightExactLinearFunctor k P D := ⟨r.tensorFunctor,r.preservesFiniteColimits,
    inferInstanceAs (r.tensorFunctor.Linear k)⟩
  let G := (relativeDeligneRestriction D k R).obj F
  let t : (bilinear G).obj ⟶ (bilinear H).obj := transformation (R := R) (H := H) w (p,q)
  have eq : r.coefficientIso.hom ≫ t.app (p,q) = 𝟙 _ := coefficient_desc (R := R) (H := H) w (p,q)
  obtain ⟨s,hs,_⟩ := existsUnique_natTrans_on_pair gp gq (F := bilinear H) (G := bilinear G)
    r.coefficientIso.hom (fun x y => by
      have h := r.coefficientIso_hom_naturality (R.obj.toFunctor.map (x ×ₘ y))
      change w.map _ _ _ ≫ _ = _ at h
      rw [w.map_pure] at h
      exact h)
  have a₁ : t ≫ s = 𝟙 _ := by
    apply natTrans_ext_on_pair gp gq (F := bilinear G) (G := bilinear G)
    change t.app (p,q) ≫ s.app (p,q) = 𝟙 _
    rw [hs]
    apply (cancel_epi r.coefficientIso.hom).mp
    rw [← Category.assoc,eq,Category.id_comp]
    exact (Category.comp_id r.coefficientIso.hom).symm
  have a₂ : s ≫ t = 𝟙 _ := by
    apply natTrans_ext_on_pair gp gq (F := bilinear H) (G := bilinear H)
    change s.app (p,q) ≫ t.app (p,q) = 𝟙 _
    rw [hs]
    exact eq
  refine ⟨F,⟨isoMk ⟨t,s,a₁,a₂⟩ ?_⟩⟩
  intro x c y
  have h := natural (R := R) (H := H) w (p,q) (R.obj.balance x c y).hom
  rw [w.map_balance] at h
  exact h

end PairMaps
end BalancedBifunctor
end CatLib
