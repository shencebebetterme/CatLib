/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:11:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DualRepresentable
public import CatLib.CategoryTheory.Abelian.ProjectiveEvaluation

/-! # Injective Yoneda probes from a dual pairing -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits Opposite FiniteCopower Category
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 650000
universe v
set_option backward.isDefEq.respectTransparency false
variable (k : Type v) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M] [Abelian N] [Linear k N]
    (P : M) [Projective P]

/-- The object representing the dual of Hom(P,−). -/
structure Partner where
  obj : M
  dual : ∀ X, (X ⟶ obj) ≃ₗ[k] Module.Dual k (P ⟶ X)
  natural : ∀ {X Y : M} (f : X ⟶ Y) (g : Y ⟶ obj) (x : P ⟶ X),
    dual X (f ≫ g) x = dual Y g (x ≫ f)

theorem exists_partner : Nonempty (Partner k P) := by
  let V := (linearCoyoneda k M).obj (op P)
  let t : FiniteVectorDual k M :=
    ⟨⟨V,linearCoyoneda_preservesFiniteColimits_of_projective k P,inferInstance⟩,
      fun X => inferInstanceAs (FiniteDimensional k (P ⟶ X))⟩
  obtain ⟨I,e,h⟩ := FiniteVectorDual.represent_dual t
  exact ⟨I,e,h⟩

namespace Partner
variable {k P} (d : Partner k P) (n : N)

omit [FiniteAbelianCategory k M] [Projective P] in
theorem injective : Injective d.obj where
  factors {X Y} g f mono := by
    let L := Linear.rightComp k P f
    have i : Function.Injective L := fun _ _ h => (cancel_mono f).mp h
    obtain ⟨r,hr⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i)
    obtain ⟨u,hu⟩ := (d.dual Y).surjective ((d.dual X g).comp r)
    refine ⟨u,(d.dual X).injective ?_⟩
    apply LinearMap.ext
    intro x
    rw [d.natural,hu,LinearMap.comp_apply]
    exact congrArg (d.dual X g) (LinearMap.congr_fun hr x)

local notation "W" => probe k P n
def projection {X : M} (f : X ⟶ d.obj) : (W).obj.obj X ⟶ n :=
  π k (P ⟶ X) n (d.dual X f)

theorem projection_natural {X Y : M} (f : X ⟶ Y) (g : Y ⟶ d.obj) :
    (W).obj.map f ≫ d.projection n g = d.projection n (f ≫ g) := by
  let V := (linearCoyoneda k M).obj (op P)
  let (x : M) : Module.Finite k (V.obj x) := inferInstanceAs (Module.Finite k (P ⟶ x))
  apply FiniteCopower.hom_ext k
  intro v
  change ι k (V.obj X) n v ≫ (ofFunctor k V n).map f ≫ _ = _
  rw [ι_ofFunctor_map_assoc]
  change ι k (P ⟶ Y) n (v ≫ f) ≫ π k _ _ (d.dual Y g) =
    ι k (P ⟶ X) n v ≫ π k _ _ (d.dual X (f ≫ g))
  rw [pair,pair,d.natural]

theorem projection_ext {X : N} {Y : M} {r s : X ⟶ (W).obj.obj Y}
    (h : ∀ f : Y ⟶ d.obj, r ≫ d.projection n f = s ≫ d.projection n f) : r = s := by
  let B := Module.finBasis k (P ⟶ Y)
  have e (j : Fin (Module.finrank k (P ⟶ Y))) :
      r ≫ π k (P ⟶ Y) n (B.coord j) = s ≫ π k (P ⟶ Y) n (B.coord j) := by
    obtain ⟨f,hf⟩ := (d.dual Y).surjective (B.coord j)
    rw [← hf]; exact h f
  have u : 𝟙 ((W).obj.obj Y) = _ := (total k (P ⟶ Y) n B).symm
  rw [← comp_id r,← comp_id s,u,Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← assoc,← assoc,e]

variable (F : RightExactLinearFunctor k M N) (p : F.obj.obj d.obj ⟶ n)

def liftAt (X : M) : F.obj.obj X ⟶ (W).obj.obj X :=
  let B := Module.finBasis k (P ⟶ X)
  ∑ j, F.obj.map ((d.dual X).symm (B.coord j)) ≫ p ≫ ι k (P ⟶ X) n (B j)

theorem liftAt_projection (X : M) (f : X ⟶ d.obj) :
    d.liftAt n F p X ≫ d.projection n f = F.obj.map f ≫ p := by
  let B := Module.finBasis k (P ⟶ X)
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : F.obj.Linear k := F.property.2
  have h : (∑ j, d.dual X f (B j) • (d.dual X).symm (B.coord j)) = f := by
    apply (d.dual X).injective
    simp only [map_sum,map_smul,LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    calc
      _ = d.dual X f (∑ j, B.coord j v • B j) := by
        simp only [map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm]
      _ = _ := congrArg _ (B.sum_repr v)
  unfold liftAt projection
  simp only [Preadditive.sum_comp,assoc,pair,Linear.comp_smul,comp_id]
  have e := congrArg (fun g => F.obj.map g ≫ p) h
  simp only [Functor.map_sum,Functor.map_smul,Preadditive.sum_comp,Linear.smul_comp] at e
  exact e

def lift : F ⟶ (W) := ObjectProperty.homMk {
  app := d.liftAt n F p
  naturality := by
    intro X Y f
    apply d.projection_ext n
    intro g
    rw [assoc,liftAt_projection,assoc,projection_natural,liftAt_projection,F.obj.map_comp,assoc] }


/-- A map to the probe is determined by the corresponding component at
the partner of P. -/
theorem lift_eq (u : F ⟶ (W)) :
    d.lift n F (u.hom.app d.obj ≫ d.projection n (𝟙 d.obj)) = u := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  apply d.projection_ext n
  intro g
  change d.liftAt n F _ X ≫ _ = _
  rw [liftAt_projection,← assoc,u.hom.naturality,assoc,projection_natural,comp_id]

theorem probe_injective [Projective d.obj] [Injective n] : Injective (W) where
  factors {G H} u f _ := by
    let := mono_app f d.obj
    let w := u.hom.app d.obj ≫ d.projection n (𝟙 d.obj)
    let t := Injective.factorThru w (f.hom.app d.obj)
    refine ⟨d.lift n H t,Eq.trans ?_ (d.lift_eq n G u)⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    apply d.projection_ext n
    intro g
    change (f.hom.app X ≫ d.liftAt n H t X) ≫ _ = d.liftAt n G w X ≫ _
    rw [assoc,liftAt_projection,liftAt_projection,← assoc,← f.hom.naturality,assoc]
    exact congrArg (G.obj.map g ≫ ·) (Injective.comp_factorThru w (f.hom.app d.obj))

end Partner

theorem injective_probe (h : ∀ I : M, Injective I → Projective I) (n : N) [Injective n] :
    Injective (probe k P n) := by
  obtain ⟨d⟩ := exists_partner k P
  let := h d.obj d.injective
  exact d.probe_injective n

end CatLib.ProjectiveEvaluation
