/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:52:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGeneratorProbe

/-! # Exactness in each variable of the Deligne product

When the abelian categories have enough projectives, exterior products of
projectives separate maps. On maps out of such products, the exterior product
of two monomorphisms is the tensor product of two injective linear maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w t l
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    [EnoughProjectives C] [EnoughProjectives D] [EnoughProjectives E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)

/-- Exterior products of projectives jointly separate morphisms. -/
theorem exterior_projectives_hom_ext {X Y : E} (f g : X ⟶ Y)
    (test : ∀ (P : C) [Projective P] (Q : D) [Projective Q] (a : (J).obj (P,Q) ⟶ X),
      a ≫ f = a ≫ g) : f = g := by
  have hz : IsZero (Abelian.image (f - g)) := by
    apply T.isZero_of_hom_from_exterior
    intro A B a
    let F := Prod.sectL C B ⋙ J
    let : PreservesFiniteColimits F := (T.tensor.property.1 B).1
    let G := Prod.sectR (Projective.over A) D ⋙ J
    let : PreservesFiniteColimits G := (T.tensor.property.2 _).1
    apply (cancel_epi (F.map (Projective.π A))).mp
    apply (cancel_epi (G.map (Projective.π B))).mp
    let : Projective (G.obj (Projective.over B)) := T.projective (Projective.over A) (Projective.over B)
    let m := G.map (Projective.π B) ≫ F.map (Projective.π A) ≫ a
    let q := Abelian.factorThruImage (f - g)
    let s := Projective.factorThru m q
    have hs : s ≫ q = m := Projective.factorThru_comp _ _
    rw [comp_zero, comp_zero]
    change m = 0
    apply (cancel_mono (Abelian.image.ι (f-g))).mp
    rw [zero_comp, ← hs, Category.assoc, show q ≫ _ = f - g from Abelian.image.fac _,
      Preadditive.comp_sub, test, sub_self]
  apply sub_eq_zero.mp
  rw [← Abelian.image.fac (f-g), hz.eq_zero_of_src (Abelian.image.ι (f-g)), comp_zero]

/-- Two monomorphisms give a monomorphism of exterior products. -/
theorem mono_map_pair {X Y : C} {A B : D} (f : X ⟶ Y) (g : A ⟶ B) [Mono f] [Mono g] :
    Mono ((J).map (f ×ₘ g)) := by
  constructor
  intro Z a b eq
  apply T.exterior_projectives_hom_ext
  intro P _ Q _ z
  obtain ⟨x, hx⟩ := (T.homEquiv P X Q A).surjective (z ≫ a)
  obtain ⟨y, hy⟩ := (T.homEquiv P X Q A).surjective (z ≫ b)
  have comp (v : (P ⟶ X) ⊗[k] (Q ⟶ A)) :
      T.homEquiv P Y Q B (TensorProduct.map (Linear.rightComp k P f) (Linear.rightComp k Q g) v) =
        T.homEquiv P X Q A v ≫ (J).map (f ×ₘ g) := by
    induction v with
    | tmul p q => simp [← Functor.map_comp]
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, Preadditive.add_comp]
  rw [← hx, ← hy]
  apply congrArg
  apply TensorProduct.map_injective_of_flat_flat (Linear.rightComp k P f) (Linear.rightComp k Q g)
    (fun _ _ h => (cancel_mono f).mp h) (fun _ _ h => (cancel_mono g).mp h)
  apply (T.homEquiv P Y Q B).injective
  rw [comp, comp, hx, hy, Category.assoc, eq, Category.assoc]

omit [EnoughProjectives E] in
private theorem limits_of_monos {A : Type*} [Category* A] [Abelian A] (F : A ⥤ E) [F.Additive]
    [PreservesFiniteColimits F] (mono : ∀ {X Y : A} (f : X ⟶ Y) [Mono f], Mono (F.map f)) :
    PreservesFiniteLimits F := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
  intro S hS
  have := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp inferInstance S hS).1,
    mono S.f⟩

/-- The exterior product is exact in its first variable. -/
theorem preservesFiniteLimits_left (B : D) : PreservesFiniteLimits (Prod.sectL C B ⋙ J) := by
  let F := Prod.sectL C B ⋙ J
  let : F.Additive := T.tensor.additiveLeft B
  let : PreservesFiniteColimits F := (T.tensor.property.1 B).1
  exact limits_of_monos F fun f _ => T.mono_map_pair f (𝟙 B)

/-- The exterior product is exact in its second variable. -/
theorem preservesFiniteLimits_right (X : C) : PreservesFiniteLimits (Prod.sectR X D ⋙ J) := by
  let F := Prod.sectR X D ⋙ J
  let : F.Additive := T.tensor.additiveRight X
  let : PreservesFiniteColimits F := (T.tensor.property.2 X).1
  exact limits_of_monos F fun g _ => T.mono_map_pair (𝟙 X) g

end CatLib.DeligneTensorProduct
