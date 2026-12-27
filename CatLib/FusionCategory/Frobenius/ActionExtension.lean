/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:12:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActionTower
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.FusionCategory.FusionChannels.GeneratorExtension
public import CatLib.CategoryTheory.Semisimple.AdjunctionCongruence

/-! # Extending naturality from powers to all acting objects

A family of isomorphisms on powers, natural for all maps between
powers, extends to a natural isomorphism on their semisimple closure.
The same retracts test equality of the tensor compatibility maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Category
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Abelian C] [Linear k C]
    [Category* D] [Abelian D] [Linear k D]
    {I : Type*} (V : I → C) (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (V n)))

include cover in
theorem Semisimple.extend_family (split : IsSplit k C) (ss : ∀ x : C, IsFiniteSemisimple x)
    (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (a : ∀ n, F.obj (V n) ≅ G.obj (V n))
    (h : ∀ n m (f : V n ⟶ V m), F.map f ≫ (a m).hom = (a n).hom ≫ G.map f) :
    ∃ t : F ≅ G, ∀ n, t.hom.app (V n) = (a n).hom := by
  have simple (i : SimpleClass C) : ∃ v : F.obj i.rep ≅ G.obj i.rep,
      ∀ m (f : i.rep ⟶ V m), F.map f ≫ (a m).hom = v.hom ≫ G.map f := by
    obtain ⟨n,⟨r⟩⟩ := cover i
    obtain ⟨v,hv⟩ := TensorLink.restrictIso F G (a n) (h n n) r
    refine ⟨v,fun m f => ?_⟩
    have q := F.map r.i ≫= h n m (r.r ≫ f)
    rwa [← assoc,← F.map_comp,r.retract_assoc,← assoc,hv,assoc,← G.map_comp,r.retract_assoc] at q
  choose v hv using simple
  obtain ⟨t,ht⟩ := iso_from_simples split ss F G v
  refine ⟨t,fun n => ?_⟩
  apply map_ext_simple F (ss _)
  intro i f
  rw [t.hom.naturality,ht,hv]

end

namespace ActionLink
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C M N : Type*} [Category.{0} C] [FusionCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory C N k]
    {E : M ⥤ N} [E.Additive] [E.Linear k] {X : C} (P : ActionLink E X)

def asIso {C M N : Type*} [Category* C] [Category* M] [Category* N] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] {E : M ⥤ N} {X : C}
    (P : ActionLink E X) : E ⋙ actionLeft N X ≅ actionLeft M X ⋙ E :=
  NatIso.ofComponents P.app (fun f => P.natural f)

omit [CharZero k] in
theorem extend (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (level X n)))
    (full : ∀ n m, (P.power n).FullPair (P.power m)) :
    ∃ L : ∀ Y : C, ActionLink E Y, (∀ Y Z, (L Y).FullPair (L Z)) ∧
      ∀ n m, ((L (level X n)).app m).hom = ((P.power n).app m).hom := by
  let F := curriedAction C N ⋙ (Functor.whiskeringLeft M N N).obj E
  let G := curriedAction C M ⋙ (Functor.whiskeringRight M M N).obj E
  let : F.Additive := ⟨fun {x y} f g => by
    ext m
    let := Functor.additive_of_preserves_binary_products (actionRight C (E.obj m))
    change (actionRight C (E.obj m)).map (f+g) = _ + _
    rw [Functor.map_add]
    rfl⟩
  let : F.Linear k := ⟨fun {x y} f c => by
    ext m
    exact (actionRight C (E.obj m)).map_smul c f⟩
  let : G.Additive := ⟨fun {x y} f g => by
    ext m
    let := Functor.additive_of_preserves_binary_products (actionRight C m)
    change E.map ((actionRight C m).map (f+g)) = _ + _
    rw [Functor.map_add,E.map_add]
    rfl⟩
  let : G.Linear k := ⟨fun {x y} f c => by
    ext m
    change E.map ((actionRight C m).map (c • f)) = c • _
    rw [Functor.map_smul,E.map_smul]
    rfl⟩
  obtain ⟨t,h⟩ := Semisimple.extend_family (level X) cover (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k:=k)) F G (fun n => (P.power n).asIso)
    (fun n m f => NatTrans.ext (funext (full n m f)))
  exact ⟨fun Y => ofIso (t.app Y),fun Y Z f m => congrArg (fun u => u.app m)
    (t.hom.naturality f),fun n m => congrArg (fun u => u.app m) (h n)⟩

omit [CharZero k] [IsAlgClosed k] in
theorem test {D : Type*} [Category* D] [Abelian D]
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (level X n)))
    (H : C ⥤ D) [H.Additive] {Y : C} {Z : D} {f g : H.obj Y ⟶ Z}
    (h : ∀ n (a : level X n ⟶ Y), H.map a ≫ f = H.map a ≫ g) : f = g := by
  apply Semisimple.map_ext_simple H (IsMultifusionCategory.semisimple (k:=k) _)
  intro i a
  obtain ⟨n,⟨r⟩⟩ := cover i
  have eq := H.map r.i ≫= h n (r.r ≫ a)
  rwa [← assoc,← assoc,← H.map_comp,r.retract_assoc] at eq

omit [CharZero k] [IsAlgClosed k] in
theorem tensor_test {D : Type*} [Category* D] [Abelian D]
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (level X n)))
    (H : C ⥤ D) [H.Additive] {U V : C} {Z : D} {f g : H.obj (U ⊗ V) ⟶ Z}
    (h : ∀ n m (a : level X n ⟶ U) (b : level X m ⟶ V),
      H.map (a ⊗ₘ b) ≫ f = H.map (a ⊗ₘ b) ≫ g) : f = g := by
  apply test cover (tensorRight V ⋙ H) (Y:=U)
  intro n a
  apply test cover (tensorLeft (level X n) ⋙ H) (Y:=V)
  intro m b
  change H.map (_ ◁ b) ≫ H.map (a ▷ V) ≫ f = H.map (_ ◁ b) ≫ H.map (a ▷ V) ≫ g
  rw [← assoc,← assoc,← H.map_comp,← tensorHom_def',h]

/-- Extend an intertwiner of the self-dual action to a strong module
functor when tensor powers are exhaustive with the given parity rule. -/
theorem Dual.leftLinear [Simple X] [ExactPairing X X] {P : ActionLink E X}
    (d : P.Dual) (step : ∀ n, TensorLink.OneNew k (level X (n+2)) (level X n))
    (apart : ∀ n, ∀ f : level X n ⟶ level X (n+1), f = 0)
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (level X n))) :
    Nonempty (E.LeftLinear C) := by
  obtain ⟨L,h,agree⟩ := P.extend cover (d.full_pair step apart)
  have mixed (n : ℕ) (Y : C) : (P.power n).FullPair (L Y) := by
    intro f m
    rw [← agree]
    exact h _ _ f m
  have tensor (Y Z : C) (m : M) :
      ((L (Y ⊗ Z)).app m).hom = (((L Y).mul (L Z)).app m).hom := by
    let := Functor.additive_of_preserves_binary_products (actionRight C (E.obj m))
    apply tensor_test cover (actionRight C (E.obj m)) (U:=Y) (V:=Z)
    intro n l a b
    obtain ⟨u,hu⟩ := P.concat n l
    have v := hu.comp (mixed _ _ (u.inv ≫ (a ⊗ₘ b)))
    rw [Iso.hom_inv_id_assoc] at v
    exact (v m).trans ((((mixed _ _ a).tensor (mixed _ _ b)) m).symm)
  let : E.LaxLeftLinear C := {
    μₗ Y m := ((L Y).app m).hom
    μₗ_naturality_left := fun f m => h _ _ f m
    μₗ_naturality_right := fun Y {_ _} f => (L Y).natural f
    μₗ_associativity := fun Y Z m => by
      rw [tensor,mul_hom]
      simp only [assoc,← E.map_comp,Iso.inv_hom_id,E.map_id,comp_id]
    μₗ_unitality := fun m => by
      have w : ((L (𝟙_ C)).app m).hom = ((unit (C:=C) E).app m).hom := agree 0 m
      rw [w,unit_hom,assoc,← E.map_comp,Iso.inv_hom_id,E.map_id,comp_id] }
  let (Y : C) (m : M) : IsIso (Functor.LaxLeftLinear.μₗ E Y m) := Iso.isIso_hom ((L Y).app m)
  exact ⟨ModuleInternalHom.leftLinearOfIsIso (C:=C) E⟩

end ActionLink
end CatLib
