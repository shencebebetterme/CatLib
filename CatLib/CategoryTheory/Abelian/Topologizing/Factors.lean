/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:17:18 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.Basic

/-! # Factorization through a subcategory closed under finite sums and subquotients -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

/-- A full subcategory closed under finite sums and subquotients.
There is no condition on extensions. -/
structure Topologizing (M : Type*) [Category* M] [Abelian M] where
  obj : ObjectProperty M
  zero : obj 0
  sub : ∀ {A B : M} (f : A ⟶ B) [Mono f], obj B → obj A
  quot : ∀ {A B : M} (f : A ⟶ B) [Epi f], obj A → obj B
  sum : ∀ {A B : M}, obj A → obj B → obj (A ⊞ B)

namespace Topologizing

variable (P : Topologizing M)

instance : P.obj.ContainsZero := ⟨0,isZero_zero _,P.zero⟩
instance : P.obj.IsClosedUnderSubobjects := ⟨fun f _ => P.sub f⟩
instance : P.obj.IsClosedUnderQuotients := ⟨fun f _ => P.quot f⟩

@[ext] theorem ext {P Q : Topologizing M} (e : ∀ X, P.obj X ↔ Q.obj X) : P = Q := by
  have : P.obj = Q.obj := funext fun X => propext (e X)
  cases P
  cases Q
  congr

theorem of_zero (h : IsZero X) : P.obj X := P.obj.prop_of_iso (h.iso (isZero_zero _)).symm P.zero

def Through (f : X ⟶ Y) : Prop := ∃ (A : M), P.obj A ∧ ∃ (a : X ⟶ A) (b : A ⟶ Y), a ≫ b = f

variable {P} {f g : X ⟶ Y}

theorem Through.image (h : P.Through f) : P.obj (Limits.image f) := by
  obtain ⟨A,p,a,b,rfl⟩ := h
  exact P.sub (Limits.image.preComp a b) (P.quot (factorThruImage b) p)

theorem Through.comp (h : P.Through f) (t : Y ⟶ Z) : P.Through (f ≫ t) := by
  obtain ⟨A,p,a,b,rfl⟩ := h
  exact ⟨_,p,a,b ≫ t,(assoc _ _ _).symm⟩

theorem Through.pre (h : P.Through f) (t : Z ⟶ X) : P.Through (t ≫ f) := by
  obtain ⟨A,p,a,b,rfl⟩ := h
  exact ⟨_,p,t ≫ a,b,assoc _ _ _⟩

theorem Through.add (h : P.Through f) (k : P.Through g) : P.Through (f + g) := by
  obtain ⟨A,p,a,b,rfl⟩ := h
  obtain ⟨B,q,c,d,rfl⟩ := k
  exact ⟨_,P.sum p q,biprod.lift a c,biprod.desc b d,biprod.lift_desc⟩

theorem Through.neg (h : P.Through f) : P.Through (-f) := by
  obtain ⟨A,p,a,b,rfl⟩ := h
  exact ⟨_,p,-a,b,Preadditive.neg_comp _ _⟩

theorem through_zero (P : Topologizing M) : P.Through (0 : X ⟶ Y) :=
  ⟨_,P.zero,0,0,zero_comp⟩

theorem through_id : P.Through (𝟙 X) ↔ P.obj X := by
  constructor
  · intro h
    obtain ⟨A,p,a,b,e⟩ := h
    have := mono_of_mono_fac e
    exact P.sub a p
  · exact fun h => ⟨_,h,𝟙 _,𝟙 _,id_comp _⟩

theorem Through.of_mono (i : Y ⟶ Z) [Mono i] (h : P.Through (f ≫ i)) : P.Through f := by
  let a := factorThruImage (f ≫ i)
  let b := Limits.image.ι (f ≫ i)
  have t : b ≫ cokernel.π i = 0 := by
    apply (cancel_epi a).mp
    rw [← assoc,show a ≫ b = _ from image.fac _,assoc,cokernel.condition,comp_zero,comp_zero]
  refine ⟨_,h.image,a,Abelian.monoLift i b t,(cancel_mono i).mp ?_⟩
  rw [assoc,Abelian.monoLift_comp]
  exact image.fac _

theorem Through.of_epi (p : Z ⟶ X) [Epi p] (h : P.Through (p ≫ f)) : P.Through f := by
  let a := factorThruImage (p ≫ f)
  let b := Limits.image.ι (p ≫ f)
  have t : kernel.ι p ≫ a = 0 := by
    apply (cancel_mono b).mp
    rw [assoc,show a ≫ b = _ from image.fac _,kernel.condition_assoc,zero_comp,zero_comp]
  refine ⟨_,h.image,Abelian.epiDesc p a t,b,(cancel_epi p).mp ?_⟩
  rw [← assoc,Abelian.comp_epiDesc]
  exact image.fac _

end Topologizing
end CatLib
