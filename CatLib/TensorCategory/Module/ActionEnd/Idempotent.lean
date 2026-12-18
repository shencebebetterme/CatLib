/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:23:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Reflector
public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Quotient monads and the maps between them -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open MonObj
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]

variable (Q : ObjectProperty M) [Q.ContainsZero] [Q.IsClosedUnderSubobjects]
    [Q.IsClosedUnderQuotients] [Q.IsClosedUnderFiniteProducts]

private theorem monHom_of_one {B : Type*} [Category* B] [MonoidalCategory B]
    {S T : B} [MonObj S] [MonObj T] (f : S ⟶ T) (h : η[S] ≫ f = η[T])
    [Epi (η[S] ▷ S)] : IsMonHom f where
  one_hom := h
  mul_hom := by
    apply (cancel_epi (η[S] ▷ S)).mp
    rw [← assoc, MonObj.one_mul, tensorHom_def, assoc (f ▷ S), ← assoc, ← comp_whiskerRight, h,
      ← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]

instance quotient_epi : Epi (quotient k P) where
  left_cancellation {G} u v h := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    exact (cancel_epi ((quotient k P).hom.app X)).mp (congrArg (fun f => f.hom.app X) h)

local notation "T" => tau k P
local notation "q" => quotient k P

theorem idempotent (X : M) :
    (q).hom.app ((T).obj.obj X) = (T).obj.map ((q).hom.app X) := by
  apply (cancel_epi ((q).hom.app X)).mp
  exact (q).hom.naturality _

instance : IsIso (q ▷ T) := by
  let a := (rightExactLinear k M M).ι.map (q ▷ T)
  let (X : M) : IsIso (a.app X) := quotient_iso k P (tau_mem k P X)
  let : IsIso a := NatIso.isIso_of_isIso_app a
  exact isIso_of_reflects_iso _ (rightExactLinear k M M).ι

@[instance_reducible] def idempotentMon {B : Type*} [Category* B] [MonoidalCategory B]
    {S : B} (e : 𝟙_ B ⟶ S) [Epi e] [IsIso (e ▷ S)] : MonObj S where
  one := e
  mul := inv (e ▷ S) ≫ (λ_ S).hom
  one_mul := IsIso.hom_inv_id_assoc _ _
  mul_one := by
    have : Epi (e ▷ 𝟙_ B) := by
      have he : e ▷ 𝟙_ B = (ρ_ _).hom ≫ e ≫ (ρ_ _).inv := by
        rw [← rightUnitor_naturality_assoc,Iso.hom_inv_id,comp_id]
      rw [he]
      infer_instance
    apply (cancel_epi (e ▷ 𝟙_ B)).mp
    rw [← whisker_exchange_assoc, IsIso.hom_inv_id_assoc, leftUnitor_naturality,
      rightUnitor_naturality]
    monoidal
  mul_assoc := by
    let m := inv (e ▷ S) ≫ (λ_ S).hom
    have h : e ▷ S ≫ m = (λ_ S).hom := IsIso.hom_inv_id_assoc _ _
    apply (cancel_epi ((e ▷ S) ▷ S)).mp
    change _ ≫ m ▷ S ≫ m = _ ≫ (α_ S S S).hom ≫ S ◁ m ≫ m
    rw [← assoc, ← comp_whiskerRight, h, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, h, leftUnitor_naturality, leftUnitor_tensor_hom, assoc,
      Iso.hom_inv_id_assoc]

instance : MonObj T := idempotentMon q

instance : IsMonHom (quotient k P) := by
  have : Epi (η[𝟙_ (RightExactLinearFunctor k M M)] ▷ 𝟙_ _) := by
    change Epi ((𝟙 _) ▷ _)
    rw [id_whiskerRight]
    infer_instance
  exact monHom_of_one _ (id_comp _)

/-- Smaller subcategories yield further quotients. -/
def restrict (h : Q ≤ P) : T ⟶ tau k Q where
  hom := {
    app X := (factors k P (X := X) (h _ (tau_mem k Q X)) ((quotient k Q).hom.app X)).choose
    naturality X Y f := by
      apply (cancel_epi ((q).hom.app X)).mp
      erw [← assoc, ← (q).hom.naturality, assoc, (factors k P (X := Y) (h _ (tau_mem k Q Y)) ((quotient k Q).hom.app Y)).choose_spec,
        ← assoc ((q).hom.app X), (factors k P (X := X) (h _ (tau_mem k Q X)) ((quotient k Q).hom.app X)).choose_spec]
      exact (quotient k Q).hom.naturality f }

theorem restrict_fac (h : Q ≤ P) : quotient k P ≫ restrict k P Q h = quotient k Q := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  exact (factors k P (X := X) (h _ (tau_mem k Q X)) ((quotient k Q).hom.app X)).choose_spec

instance (h : Q ≤ P) : Epi (restrict k P Q h) := epi_of_epi_fac (restrict_fac k P Q h)

instance (h : Q ≤ P) : IsMonHom (restrict k P Q h) := by
  have : Epi (η[T] ▷ T) := inferInstanceAs (Epi (q ▷ T))
  exact monHom_of_one _ (restrict_fac k P Q h)

end CatLib.ActionEnd
