/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:39:18 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.LocalCenter
public import CatLib.TensorCategory.Condensation.FreeTensor

/-! # Condensation of central objects

Let `A⁺ = (A,c_{A,-})` in the Drinfeld center. A local `A⁺`-module
`(M,b,ρ)` has a half-braiding on its underlying `A`-module, characterized
by `b̄_N ∘ q_{M,N} = q_{N,M} ∘ b_{UN}`. See Schauenburg,
*The monoidal center construction and bimodules*, J. Pure Appl. Algebra 158 (2001), 325–346.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj RightModules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A]

/-- The algebra `A⁺ = (A,c_{A,-})` in the Drinfeld center. -/
abbrev centralAlgebra : Mon (Center C) := (Center.ofBraided C).mapMon.obj (Mon.mk A)

/-- Forget the half-braiding on a central module, sending `(M,b,ρ) ↦ (M,ρ)`. -/
def underlying (M : RightModules (centralAlgebra A).X) : RightModules A :=
  ofAction (X := M.A.1) {
    act := M.a.f
    unit := by
      have h := congrArg Center.Hom.f M.action.unit
      change M.A.1 ◁ (𝟙 _ ≫ η[A]) ≫ M.a.f = (ρ_ M.A.1).hom at h
      simpa only [Category.id_comp] using h
    assoc := by
      have h := congrArg Center.Hom.f M.action.assoc
      simp only [Center.comp_f, Center.whiskerLeft_f, Center.associator_inv_f, Center.whiskerRight_f] at h
      change M.A.1 ◁ (𝟙 _ ≫ μ[A]) ≫ M.a.f = (α_ M.A.1 A A).inv ≫ M.a.f ▷ A ≫ M.a.f at h
      simpa only [Category.id_comp] using h }

/-- Locality in the center gives `ρ c_{A,M} b_A = ρ` on carriers. -/
theorem action_local (M : LocalModules (centralAlgebra A).X) :
    (M.obj.A.2.β A).hom ≫ (β_ A M.obj.A.1).hom ≫ M.obj.a.f = M.obj.a.f := by
  have h := congrArg Center.Hom.f M.property
  change ((M.obj.A.2.β A).hom ≫ (β_ A M.obj.A.1).hom) ≫ M.obj.a.f = M.obj.a.f at h
  simpa only [Category.assoc] using h

variable (M : LocalModules (centralAlgebra A).X) (N : RightModules A) {T : C} (f : N.A ⊗ M.obj.A.1 ⟶ T)
  (bal : N.a ▷ M.obj.A.1 ≫ f =
    (α_ N.A A M.obj.A.1).hom ≫ N.A ◁ (underlying A M.obj).action.braidedLeftAction ≫ f)

include bal in
/-- Sliding the action past `b_N` yields right-linearity after a balanced map. -/
theorem centralAction :
    (M.obj.A.2.β N.A).hom ▷ A ≫ (α_ N.A M.obj.A.1 A).hom ≫ N.A ◁ M.obj.a.f ≫ f =
      (α_ M.obj.A.1 N.A A).hom ≫ M.obj.A.1 ◁ N.a ≫ (M.obj.A.2.β N.A).hom ≫ f := by
  rw [M.obj.A.2.naturality_assoc, M.obj.A.2.monoidal]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, bal, Iso.inv_hom_id_assoc,
    RightModuleObject.braidedLeftAction, action, whiskerLeft_comp]
  simpa only [underlying, ofAction, whiskerLeft_comp, Category.assoc] using
    congrArg (fun g => (M.obj.A.2.β N.A).hom ▷ A ≫ (α_ N.A M.obj.A.1 A).hom ≫ N.A ◁ g ≫ f)
      (action_local A M).symm

include bal in
/-- Precomposing with `b_N` sends a balanced pairing on `N ⊗ M` to one on `M ⊗ N`. -/
theorem centralBalanced :
    M.obj.a.f ▷ N.A ≫ (M.obj.A.2.β N.A).hom ≫ f =
      (α_ M.obj.A.1 A N.A).hom ≫ M.obj.A.1 ◁ N.action.braidedLeftAction ≫
        (M.obj.A.2.β N.A).hom ≫ f := by
  rw [reassoc_of% M.obj.a.comm N.A]
  change ((M.obj.A ⊗ (centralAlgebra A).X).2.β N.A).hom ≫ _ = _
  rw [Center.tensor_β]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, RightModuleObject.braidedLeftAction, action, whiskerLeft_comp]
  have h := congrArg ((α_ M.obj.A.1 N.A A).inv ≫ ·) (centralAction A M N f bal)
  simpa only [centralAlgebra, Functor.mapMon, Center.ofBraided, Center.ofBraidedObj,
    Center.tensor_fst, Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun g => (α_ M.obj.A.1 A N.A).hom ≫ M.obj.A.1 ◁ (β_ A N.A).hom ≫ g) h

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The crossing `M ⊗_A N → N ⊗_A M` induced by `b_{UN}` across the quotient. -/
def crossing : underlying A M.obj ⊗ N ⟶ N ⊗ underlying A M.obj where
  f := tensorDesc _ _ _ (centralBalanced A M N (tensorQuotient N (underlying A M.obj))
    (tensorQuotient_balanced N (underlying A M.obj)))
  h := by
    let U := underlying A M.obj
    let g := tensorDesc U N _ (centralBalanced A M N (tensorQuotient N U) (tensorQuotient_balanced N U))
    change g ▷ A ≫ _ = _ ≫ g
    have eq : tensorQuotient U N ≫ g = (M.obj.A.2.β N.A).hom ≫ tensorQuotient N U :=
      tensorQuotient_desc ..
    apply (cancel_epi (tensorQuotient U N ▷ A)).mp
    rw [← comp_whiskerRight_assoc, eq, comp_whiskerRight, Category.assoc, tensorQuotient_action,
      tensorQuotient_action_assoc, eq]
    exact centralAction A M N _ (tensorQuotient_balanced N U)

@[reassoc] theorem quotient_crossing :
    tensorQuotient (underlying A M.obj) N ≫ (crossing A M N).f =
      (M.obj.A.2.β N.A).hom ≫ tensorQuotient N (underlying A M.obj) :=
  tensorQuotient_desc _ _ _ (centralBalanced A M N (tensorQuotient N (underlying A M.obj))
    (tensorQuotient_balanced N (underlying A M.obj)))

/-- On the regular module the crossing is `λ_M⁻¹ ∘ ρ_M`. -/
theorem crossing_unit : crossing A M (𝟙_ (RightModules A)) =
    (ρ_ (underlying A M.obj)).hom ≫ (λ_ (underlying A M.obj)).inv := by
  apply (cancel_mono (λ_ (underlying A M.obj)).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient (underlying A M.obj) (𝟙_ (RightModules A)))).mp
  change _ ≫ (crossing _ _ _).f ≫ (λ_ (underlying A M.obj)).hom.f = _
  rw [quotient_crossing_assoc, LocalModules.quotient_leftUnitor, LocalModules.quotient_rightUnitor]
  exact action_local A M

local instance (L N : RightModules A) :
    Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget L N) := by
  rw [RightModules.forget_tensorator]; infer_instance

local instance (L N P : RightModules A) :
    Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget L N ▷ (rightModuleMonad A).forget.obj P) := by
  rw [RightModules.forget_tensorator]; infer_instance

@[reassoc] theorem tensorator_crossing :
    Functor.LaxMonoidal.μ (rightModuleMonad A).forget (underlying A M.obj) N ≫
      (rightModuleMonad A).forget.map (crossing A M N) =
      (M.obj.A.2.β N.A).hom ≫ Functor.LaxMonoidal.μ (rightModuleMonad A).forget N (underlying A M.obj) := by
  simp only [RightModules.forget_tensorator]
  exact quotient_crossing A M N

/-- Balancing is reflected by the half-braiding. Cancel the crossing of the
algebra with `N` in the module equation, then use locality of `M`. -/
theorem centralInverseBalanced :
    N.a ▷ M.obj.A.1 ≫ (M.obj.A.2.β N.A).inv ≫ tensorQuotient (underlying A M.obj) N =
      (α_ N.A A M.obj.A.1).hom ≫ N.A ◁ (underlying A M.obj).action.braidedLeftAction ≫
        (M.obj.A.2.β N.A).inv ≫ tensorQuotient (underlying A M.obj) N := by
  let U := underlying A M.obj
  let b := M.obj.A.2
  let q := tensorQuotient U N
  let g := (b.β N.A).inv ≫ q
  have eq : (b.β N.A).hom ≫ g = q := Iso.hom_inv_id_assoc _ _
  have h : M.obj.a.f ▷ N.A ≫ (b.β N.A).hom ≫ g =
      (α_ M.obj.A.1 A N.A).hom ≫ M.obj.A.1 ◁ N.action.braidedLeftAction ≫ q := by
    rw [eq]
    exact tensorQuotient_balanced U N
  rw [reassoc_of% M.obj.a.comm N.A] at h
  change ((M.obj.A ⊗ (centralAlgebra A).X).2.β N.A).hom ≫ _ = _ at h
  rw [Center.tensor_β] at h
  have slide : (α_ M.obj.A.1 N.A A).inv ≫ (b.β N.A).hom ▷ A ≫
      (α_ N.A M.obj.A.1 A).hom ≫ N.A ◁ M.obj.a.f ≫ g = M.obj.A.1 ◁ N.a ≫ q := by
    apply (cancel_epi (M.obj.A.1 ◁ (β_ A N.A).hom)).mp
    apply (cancel_epi (α_ M.obj.A.1 A N.A).hom).mp
    simpa only [centralAlgebra, Functor.mapMon, Center.ofBraided, Center.ofBraidedObj,
      Center.tensor_fst, Category.assoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, RightModuleObject.braidedLeftAction, action, whiskerLeft_comp] using h
  change _ ≫ g = _ ≫ _ ≫ g
  apply (cancel_epi (b.β (N.A ⊗ A)).hom).mp
  rw [← b.naturality_assoc, eq, b.monoidal]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change _ = _ ≫ _ ≫ _ ≫ N.A ◁ (b.β A).hom ≫ N.A ◁ ((β_ A M.obj.A.1).hom ≫ M.obj.a.f) ≫ g
  rw [← whiskerLeft_comp_assoc, action_local]
  exact slide.symm

/-- Both directions descend to the balanced quotient. In particular the
module category itself need not be rigid. -/
instance crossing_isIso : IsIso (crossing A M N) := by
  let U := underlying A M.obj
  let g := tensorDesc N U _ (centralInverseBalanced A M N)
  have p : tensorQuotient N U ≫ g = (M.obj.A.2.β N.A).inv ≫ tensorQuotient U N :=
    tensorQuotient_desc ..
  have iso : IsIso (crossing A M N).f := ⟨g, by
    apply (cancel_epi (tensorQuotient U N)).mp
    rw [quotient_crossing_assoc, p, Iso.hom_inv_id_assoc, Category.comp_id], by
    apply (cancel_epi (tensorQuotient N U)).mp
    rw [← Category.assoc, p, Category.assoc, quotient_crossing,
      Iso.inv_hom_id_assoc, Category.comp_id]⟩
  let : IsIso ((rightModuleMonad A).forget.map (crossing A M N)) := iso
  exact isIso_of_reflects_iso (crossing A M N) (rightModuleMonad A).forget

/-- A local central module induces a half-braiding on `UM` with every right `A`-module. -/
def halfBraiding : HalfBraiding (underlying A M.obj) where
  β T := asIso (crossing A M T)
  naturality := descendedHalfBraiding_natural (rightModuleMonad A).forget (underlying A M.obj)
    M.obj.A.2 (fun T => crossing A M T) (fun T => tensorator_crossing A M T)
  monoidal N P := by
    have h := descendedHalfBraiding_hexagon (rightModuleMonad A).forget (underlying A M.obj)
      M.obj.A.2 (fun T => crossing A M T)
      (fun T => tensorator_crossing A M T) N P
    rw [Iso.eq_inv_comp]
    apply (cancel_mono (α_ N P _).hom).mp
    simpa only [asIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- The central descent functor `Z(C)⁰_{A⁺} ⥤ Z(C_A)` sends `(M,b,ρ) ↦ ((M,ρ),b̄)`. -/
def toCenter : LocalModules (centralAlgebra A).X ⥤ Center (RightModules A) where
  obj M := ⟨underlying A M.obj, halfBraiding A M⟩
  map {M P} f := by
    let g : underlying A M.obj ⟶ underlying A P.obj :=
      ⟨f.hom.f.f, congrArg Center.Hom.f f.hom.h⟩
    refine ⟨g, fun N => ?_⟩
    apply (rightModuleMonad A).forget.map_injective
    apply (cancel_epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget (underlying A M.obj) N)).mp
    change _ ≫ (rightModuleMonad A).forget.map (g ▷ N ≫ crossing A P N) =
      _ ≫ (rightModuleMonad A).forget.map (crossing A M N ≫ N ◁ g)
    rw [Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.map_comp,
      tensorator_crossing A P N, tensorator_crossing_assoc A M N]
    change f.hom.f.f ▷ N.A ≫ (P.obj.A.2.β N.A).hom ≫ _ = _
    rw [f.hom.f.comm_assoc]
    congr 1
    exact Functor.LaxMonoidal.μ_natural_right (rightModuleMonad A).forget N g

/-- Intertwining the descended crossings implies intertwining every original `b_X`.
Testing on free modules uses the isomorphism `X ⊗ UP ≅ U(F(X) ⊗_A P)`. -/
theorem intertwines {M P : LocalModules (centralAlgebra A).X}
    (g : (toCenter A).obj M ⟶ (toCenter A).obj P) (X : C) :
    g.f.f ▷ X ≫ (P.obj.A.2.β X).hom = (M.obj.A.2.β X).hom ≫ X ◁ g.f.f := by
  let T := rightModuleMonad A
  let N := T.free.obj X
  let V := underlying A P.obj
  let U := underlying A M.obj
  have h := congrArg (fun p => Functor.LaxMonoidal.μ T.forget U N ≫ T.forget.map p) (g.comm N)
  change _ ≫ T.forget.map (g.f ▷ N ≫ crossing A P N) =
    _ ≫ T.forget.map (crossing A M N ≫ N ◁ g.f) at h
  erw [Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.map_comp,
    tensorator_crossing A P N, tensorator_crossing_assoc A M N,
    ← Functor.LaxMonoidal.μ_natural_right] at h
  simp only [RightModules.forget_tensorator] at h
  change g.f.f ▷ N.A ≫ (P.obj.A.2.β N.A).hom ≫ tensorQuotient N V =
    (M.obj.A.2.β N.A).hom ≫ N.A ◁ g.f.f ≫ tensorQuotient N V at h
  have mono : IsIso (freeTensorIso A X V).hom.f :=
    inferInstanceAs (IsIso (T.forget.mapIso (freeTensorIso A X V)).hom)
  apply (cancel_mono (freeTensorIso A X V).hom.f).mp
  rw [freeTensorIso_hom]
  simp only [Category.assoc]
  erw [← P.obj.A.2.naturality_assoc, ← whisker_exchange_assoc, h,
    whisker_exchange_assoc, M.obj.A.2.naturality_assoc]
  rfl

/-- Central descent induces a bijection on Hom spaces. The preimage of a map
`g` has the same underlying arrow, recovered by testing on every `F(X)`. -/
def fullyFaithful : (toCenter A).FullyFaithful where
  preimage g := (IsLocalModule (centralAlgebra A).X).homMk {
    f := ⟨g.f.f, intertwines A g⟩
    h := Center.ext _ _ g.f.h }
  map_preimage _ := Center.ext _ _ (Monad.Algebra.Hom.ext rfl)
  preimage_map _ := ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext (Center.ext _ _ rfl))

end CatLib.CentralCondensation
